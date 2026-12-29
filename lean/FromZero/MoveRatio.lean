-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TiltCost
public import FromZero.MovedGraph
public import FromZero.MoveDensity
public import FromZero.LocalMove
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

section MoveRatioHelpers

/-- A relabeling that fixes both set differences gives the same
multiplicative change on the two products, in cross-multiplied form. -/
private lemma ratio_prod_cross {ι : Type} [DecidableEq ι]
    (S T : Finset ι) (e : ι → ι) (f : ι → ℝ)
    (hS : ∀ i ∈ S \ T, e i = i) (hT : ∀ i ∈ T \ S, e i = i) :
    (∏ i ∈ S, f (e i)) * (∏ i ∈ T, f i) =
      (∏ i ∈ T, f (e i)) * (∏ i ∈ S, f i) := by
  have hs : (∏ i ∈ S \ T, f (e i)) = ∏ i ∈ S \ T, f i :=
    Finset.prod_congr rfl fun i hi => congrArg f (hS i hi)
  have ht : (∏ i ∈ T \ S, f (e i)) = ∏ i ∈ T \ S, f i :=
    Finset.prod_congr rfl fun i hi => congrArg f (hT i hi)
  rw [← Finset.prod_inter_mul_prod_sdiff S T (fun i => f (e i)),
    ← Finset.prod_inter_mul_prod_sdiff T S f,
    ← Finset.prod_inter_mul_prod_sdiff T S (fun i => f (e i)),
    ← Finset.prod_inter_mul_prod_sdiff S T f,
    Finset.inter_comm T S, hs, ht]
  ring

variable {A : Type} [Fintype A] [DecidableEq A]
    {Y : Config A} {u : Defect A} {z : A} {π τ : Pairs A}

omit [Fintype A] in
private lemma ratio_site_fixed (hz : (u.1,z) ∉ Y)
    {b : Bool} {x : A} (hx : (b,x) ∈ Y) (hne : u ≠ (b,x)) :
    moveSite u z b x = x := by
  rw [moveSite_eq]
  by_cases hb : b = u.1
  · rw [ite_eq_left hb]
    have hxu : x ≠ u.2 := by
      intro he
      exact hne (Prod.ext hb.symm he.symm)
    have hxz : x ≠ z := by
      intro he
      apply hz
      simpa only [hb,he] using hx
    exact Equiv.swap_apply_of_ne_of_ne hxu hxz
  · rw [ite_eq_right hb]

/-- Agreement at the moved defect forces every edge belonging to
only one of the matchings to be fixed. -/
private lemma ratio_pair_sdiff (hz : (u.1,z) ∉ Y) (hπ : Valid Y π)
    (hi : ∀ v, incident π u v ↔ incident τ u v) :
    ∀ p ∈ π \ τ, movePair u z p = p := by
  intro p hp
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hh,hd⟩ := cluster_pair_ends hπ hp
  refine Prod.ext (ratio_site_fixed hz hh ?_) (ratio_site_fixed hz hd ?_)
  · intro he
    rw [he] at hi
    have he' : p ∈ π ↔ p ∈ τ := by
      simpa [incident] using hi (true,p.2)
    exact hn (he'.mp hp)
  · intro he
    rw [he] at hi
    have he' : p ∈ π ↔ p ∈ τ := by
      simpa [incident] using hi (false,p.1)
    exact hn (he'.mp hp)

/-- At a hole in Y the incident edges determine whether it is a mark.
Thus a mark belonging to only one matching cannot be moved. -/
private lemma ratio_mark_sdiff (hz : (u.1,z) ∉ Y)
    (hi : ∀ v, incident π u v ↔ incident τ u v) :
    ∀ x ∈ marks Y π \ marks Y τ, moveSite u z false x = x := by
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  have hh : x ∈ holes Y := (Finset.mem_sdiff.mp hx).1
  have hy : (false,x) ∈ Y := (Finset.mem_filter.mp hh).2
  refine ratio_site_fixed hz hy ?_
  intro he
  rw [he] at hi
  apply hn
  refine Finset.mem_sdiff.mpr ⟨hh,?_⟩
  intro hm
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hm
  have he' : incident τ (false,x) (true,p.2) := by
    rw [← hpx]
    exact Or.inl ⟨rfl,rfl,hp⟩
  exact not_incident_of_mark hx ((hi (true,p.2)).mpr he')

/-- The tilted weight change depends only on the incident edges at u.
The pair factors and the single-site factors satisfy separate product
identities, so no division by individual factors is needed. -/
private lemma ratio_weight_cross (W : Weights A) (t : Bool)
    (hz : (u.1,z) ∉ Y) (hπ : Valid Y π) (hτ : Valid Y τ)
    (hi : ∀ v, incident π u v ↔ incident τ u v) :
    weight W (Y.image (move u z)) t (movePairs u z π) * weight W Y t τ =
      weight W (Y.image (move u z)) t (movePairs u z τ) * weight W Y t π := by
  let f : A × A → ℝ := fun p =>
    W.w p.1 p.2 * (if t then 1 - W.seed.pair p.1 p.2 else 1)
  let g : A → ℝ := fun x => if t then 1 - W.seed.single x else 1
  have hi' : ∀ v, incident τ u v ↔ incident π u v :=
    fun v => (hi v).symm
  have hp := ratio_prod_cross π τ (movePair u z) f
    (ratio_pair_sdiff hz hπ hi) (ratio_pair_sdiff hz hτ hi')
  have hm := ratio_prod_cross (marks Y π) (marks Y τ) (moveSite u z false) g
    (ratio_mark_sdiff hz hi) (ratio_mark_sdiff hz hi')
  rw [weight_move_eq,weight_move_eq]
  unfold weight
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) hp hm

/-- If both positions of the moved species are absent, the relabeling
fixes the configuration and every valid matching. -/
private lemma ratio_move_fixed (hz : (u.1,z) ∉ Y) (hu : u ∉ Y) :
    Y.image (move u z) = Y ∧
      ∀ π, Valid Y π → movePairs u z π = π := by
  have hsite {b : Bool} {x : A} (hx : (b,x) ∈ Y) :
      moveSite u z b x = x :=
    ratio_site_fixed hz hx (fun he => hu (he.symm ▸ hx))
  constructor
  · conv_rhs => rw [← Finset.image_id (s := Y)]
    refine Finset.image_congr ?_
    rintro ⟨b,x⟩ hx
    exact Prod.ext rfl (hsite hx)
  intro π hπ
  rw [movePairs_eq_image]
  conv_rhs => rw [← Finset.image_id (s := π)]
  refine Finset.image_congr fun p hp => ?_
  obtain ⟨hh,hd⟩ := cluster_pair_ends hπ hp
  exact Prod.ext (hsite hh) (hsite hd)

/-- Normalize the moved weight by the two partition functions.
One factor of K comes from the weight comparison and the other
from the reverse partition comparison. -/
private lemma ratio_of_near_move {W : Weights A} {dist : A → A → ℝ}
    {r : ℕ} {K : ℝ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed Y) (hk : 0 < K) (hb : MoveBound W dist r K Y)
    (hm : nearMove dist r Y u z) (t : Bool) :
    ∃ w, LocalRatio W Y {u} t (K ^ 2) w ∧
      ∀ g : Pairs A → ℝ,
        mean W (Y.image (move u z)) t g =
          mean W Y t (fun π => w π * g (movePairs u z π)) := by
  have ha' : allowed (Y.image (move u z)) :=
    (allowed_image_move (X := Y) u z).2 ha
  have hZ := partition_pos W hw hs ha t
  have hZ' := partition_pos W hw hs ha' t
  have hμ (π : Pairs A) : 0 < massAt W Y t π :=
    div_pos (weight_pos W hw hs Y t π) hZ
  let w : Pairs A → ℝ := fun π =>
    massAt W (Y.image (move u z)) t (movePairs u z π) / massAt W Y t π
  have hmean (g : Pairs A → ℝ) :
      mean W (Y.image (move u z)) t g =
        mean W Y t (fun π => w π * g (movePairs u z π)) := by
    rw [mean_by_mass,mean_by_mass,← matchings_image_movePairs Y u z,
      Finset.sum_image (movePairs_injective u z).injOn]
    refine Finset.sum_congr rfl fun π _ => ?_
    dsimp only [w]
    rw [← mul_assoc,mul_div_cancel₀ _ (hμ π).ne']
  obtain ⟨hp,hwt⟩ := hb u z hm t
  refine ⟨w,⟨?_,?_,?_⟩,hmean⟩
  · simpa only [mul_one,mean_const W hZ'] using (hmean (fun _ => 1)).symm
  · intro π hπ
    have hmem : π ∈ matchings Y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hπ⟩
    have hle : massAt W (Y.image (move u z)) t (movePairs u z π) ≤
        K ^ 2 * massAt W Y t π :=
      ratio_of_fiber hZ hZ' hk.le (weight_pos W hw hs Y t π).le
        hp.1 (hwt π hmem).2
    have hnn : 0 ≤ massAt W (Y.image (move u z)) t (movePairs u z π) :=
      massAt_nonneg (W := W) hw hs _ _ _
    exact ⟨div_nonneg hnn (hμ π).le,(div_le_iff₀ (hμ π)).2 hle⟩
  · intro π τ hπ hτ hi
    have he := hi u (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,hm.1⟩)
    dsimp only [w]
    rw [div_eq_iff (hμ π).ne',div_mul_eq_mul_div,eq_div_iff (hμ τ).ne']
    unfold massAt
    rw [div_mul_div_comm,div_mul_div_comm,ratio_weight_cross W t hm.2.1 hπ hτ he]

end MoveRatioHelpers

/-- The matching law after a move has a normalized local density
for either tilt, including on a subset from which the moved defect
may already have been deleted. -/
theorem move_ratio {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {X : Config (V d L)} {u : Defect (V d L)} {z : V d L}
    (hm : nearMove (distance (d := d)) r X u z) (t : Bool)
    (Y : Config (V d L)) (hY : Y ⊆ X) (ha : allowed Y) :
    let W := law (d := d) s
    ∃ w, LocalRatio W Y {u} t (moveConst d r ^ 2) w ∧
      ∀ g : Pairs (V d L) → ℝ,
        mean W (Y.image (move u z)) t g =
          mean W Y t (fun π => w π * g (movePairs u z π)) := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hz : (u.1,z) ∉ Y := fun h => hm.2.1 (hY h)
  by_cases hu : u ∈ Y
  · have hm' : nearMove (distance (d := d)) r Y u z :=
      ⟨hu,hz,hm.2.2⟩
    exact ratio_of_near_move (W := W) hw hs ha (moveConst_pos d r)
      (move_bound_law d r hs Y) hm' t
  obtain ⟨hfix,hpairs⟩ := ratio_move_fixed hz hu
  have hZ : 0 < partition W Y t := partition_pos W hw hs ha t
  have hK : 1 ≤ moveConst d r := by
    unfold moveConst
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)))
  refine ⟨fun _ => 1,⟨mean_const W hZ 1,
    fun _ _ => ⟨zero_le_one,one_le_pow₀ hK⟩,
    fun _ _ _ _ _ => rfl⟩,?_⟩
  intro g
  rw [hfix]
  refine mean_congr_valid W Y t fun π hπ => ?_
  simp only [hpairs π hπ,one_mul]

end Match

end FromZero
