-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GeometricPart
public import ExactHubbard.Grad
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

/-- On a nonempty finite support the oscillation is attained by a pair
of sites and bounds every other pairwise difference. -/
lemma gradOsc_spec (G : Layout d L) (j : ℕ) (x : V d L) (hQ : Q.Nonempty) :
    Match.onSupport Q (G.χsq j x) (gradOsc G j x Q) ∧
    ∃ y ∈ Q, ∃ z ∈ Q,
      gradOsc G j x Q = |G.χsq j x y - G.χsq j x z| := by
  let S : Set ℝ := {v | ∃ y ∈ Q, ∃ z ∈ Q,
    v = |G.χsq j x y - G.χsq j x z|}
  have hf : S.Finite := by
    refine (Set.finite_range (fun a : V d L × V d L =>
      |G.χsq j x a.1 - G.χsq j x a.2|)).subset ?_
    rintro _ ⟨y,_,z,_,rfl⟩
    exact ⟨(y,z),rfl⟩
  obtain ⟨a,ha⟩ := hQ
  have hn : S.Nonempty := ⟨_,a,ha,a,ha,rfl⟩
  have hm : sSup S ∈ S := hf.isCompact.sSup_mem hn
  refine ⟨?_,hm⟩
  intro y hy z hz
  exact le_csSup hf.bddAbove ⟨y,hy,z,hz,rfl⟩

/-- The absolute gradient bound for the unsquared product cutoff
accumulates along a simple path inside the support. -/
lemma grad_cutoff_diam (hj : j ≤ G.k)
    (hQ : Perturbation.Supported (d := d) r Q) (x : V d L) :
    Match.onSupport Q (blockCutoff d L G.q (G.sideAt j) x)
      (8*(r:ℝ)/G.q) := by
  have hq : G.q ∣ G.sideAt j := dvd_mul_left _ _
  have hv : Grad.VariesOn (d := d) (blockCutoff d L G.q (G.sideAt j) x)
      Q (8/(G.q:ℝ)) := by
    intro y _ z _ hyz
    exact blockCutoff_regular hq (level_dvd G hj) x y z hyz
  have hd : 0 ≤ 8/(G.q:ℝ) := by positivity
  intro y hy z hz
  refine (Grad.diam hv hd hQ.2 hy hz).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ.1) hd).trans_eq (by ring)

/-- Away from the outer face layer, each edge of an induced walk
costs at most a factor four in the squared profile. -/
lemma profile_relative_on_support (hg : Prescribed G) (hj : j ≤ G.k)
    (hx : x ∈ G.centers j) (hQ : Perturbation.Supported (d := d) r Q)
    (hf : Disjoint Q (faceLayer d L G.q (G.sideAt j) x))
    {a y : V d L} (ha : a ∈ Q) (hy : y ∈ Q) :
    G.χsq j x y ≤ (4:ℝ)^r * G.χsq j x a := by
  have along {u v : ↥(Q : Set (V d L))}
      (p : ((torusGraph d.toNat L).induce (Q : Set (V d L))).Walk u v) :
      G.χsq j x v.val ≤ (4:ℝ)^p.length * G.χsq j x u.val := by
    induction p with
    | nil => simp
    | @cons u z v huz p ih =>
      have he := profile_relative G hg hj hx (x := u.val) (y := z.val) huz
        (Finset.disjoint_left.mp hf u.property)
      rw [SimpleGraph.Walk.length_cons,pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left he (by positivity))
  obtain ⟨p,hp⟩ := hQ.2.exists_isPath ⟨a,ha⟩ ⟨y,hy⟩
  have hl : p.length ≤ Q.card := by simpa using hp.length_lt.le
  have h₀ : 0 ≤ G.χsq j x a := by
    rw [profile_eq G hg hj hx a]
    exact sq_nonneg _
  exact (along p).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (hl.trans hQ.1)) h₀)

private lemma cutoff_sq_from_variation {a b t : ℝ} (h : |a-b| ≤ t) :
    a^2 ≤ 2*b^2 + 2*t^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith only [hs,sq_nonneg (a-2*b)]

/-- Control the profile everywhere on the support from its value at
one site. A support meeting the face layer receives an additive error
bounded by the sum of the face indicators. -/
lemma profile_bound_on_support (hg : Prescribed G) (hj : j ≤ G.k)
    (hx : x ∈ G.centers j) (hQ : Perturbation.Supported (d := d) r Q)
    {a y : V d L} (ha : a ∈ Q) (hy : y ∈ Q) :
    G.χsq j x y ≤ 2 * ((4:ℝ)^r * G.χsq j x a) +
      2 * (8*(r:ℝ)/G.q)^2 *
        (∑ z ∈ Q, Match.ind (z ∈ faceLayer d L G.q (G.sideAt j) x)) := by
  let t := 8*(r:ℝ)/G.q
  let F := faceLayer d L G.q (G.sideAt j) x
  let N := ∑ z ∈ Q, Match.ind (z ∈ F)
  have hn (z : V d L) (_ : z ∈ Q) := Match.ind_nonnegative (z ∈ F)
  have hN : 0 ≤ N := Finset.sum_nonneg hn
  have ha₀ : 0 ≤ G.χsq j x a := by
    rw [profile_eq G hg hj hx a]
    exact sq_nonneg _
  have h₄ : G.χsq j x a ≤ (4:ℝ)^r * G.χsq j x a :=
    le_mul_of_one_le_left ha₀ (one_le_pow₀ (by norm_num))
  change G.χsq j x y ≤ 2 * ((4:ℝ)^r * G.χsq j x a) + 2*t^2*N
  by_cases hf : Disjoint Q F
  · have hr := profile_relative_on_support hg hj hx hQ hf ha hy
    exact le_add_of_le_of_nonneg
      (hr.trans (le_mul_of_one_le_left (ha₀.trans h₄) (by norm_num)))
      (mul_nonneg (by positivity) hN)
  obtain ⟨z,hz,hF⟩ := Finset.not_disjoint_iff.mp hf
  have hhit : 1 ≤ N :=
    le_trans (by simp [Match.ind,hF]) (Finset.single_le_sum hn hz)
  have hnear : G.χsq j x y ≤ 2 * G.χsq j x a + 2*t^2 := by
    rw [profile_eq G hg hj hx y,profile_eq G hg hj hx a]
    exact cutoff_sq_from_variation (grad_cutoff_diam hj hQ x y hy a ha)
  exact hnear.trans (add_le_add (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    (le_mul_of_one_le_right (by positivity) hhit))

/-- The oscillation lies in the unit interval and is at most twice
the cutoff diameter. Any common upper bound for the squared profile
also gives a quadratic oscillation estimate. -/
lemma gradOsc_bounds (hg : Prescribed G) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (hQ : Perturbation.Supported (d := d) r Q) :
    gradOsc G j x Q ∈ Set.Icc (0:ℝ) 1 ∧
    gradOsc G j x Q ≤ 16*(r:ℝ)/G.q ∧
    Match.onSupport Q (G.χsq j x) (gradOsc G j x Q) ∧
    ∀ B : ℝ, (∀ y ∈ Q, G.χsq j x y ≤ B) →
      gradOsc G j x Q ^ 2 ≤ 4*(8*(r:ℝ)/G.q)^2*B := by
  obtain ⟨a⟩ := hQ.2.nonempty
  obtain ⟨hon,y,hy,z,hz,he⟩ :=
    gradOsc_spec (Q := Q) G j x ⟨a.val,a.property⟩
  let χ := blockCutoff d L G.q (G.sideAt j) x
  have hq : G.q ∣ G.sideAt j := dvd_mul_left _ _
  have hχ (u : V d L) : χ u ∈ Set.Icc (0:ℝ) 1 :=
    blockCutoff_mem_Icc hq (level_dvd G hj) x u
  have hs (u : V d L) : G.χsq j x u = χ u ^ 2 := profile_eq G hg hj hx u
  have hd : |χ y - χ z| ≤ 8*(r:ℝ)/G.q :=
    grad_cutoff_diam hj hQ x y hy z hz
  have he' : gradOsc G j x Q = (χ y + χ z) * |χ y - χ z| := by
    rw [he,hs y,hs z,sq_sub_sq,abs_mul,
      abs_of_nonneg (add_nonneg (hχ y).1 (hχ z).1)]
  refine ⟨⟨?_,?_⟩,?_,hon,?_⟩
  · rw [he]
    exact abs_nonneg _
  · rw [he,hs y,hs z,abs_sub_le_iff]
    exact ⟨(sub_le_self _ (sq_nonneg (χ z))).trans (pow_le_one₀ (hχ y).1 (hχ y).2),
      (sub_le_self _ (sq_nonneg (χ y))).trans (pow_le_one₀ (hχ z).1 (hχ z).2)⟩
  · rw [he']
    exact (mul_le_mul (add_le_add (hχ y).2 (hχ z).2) hd
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · intro B hB
    have h₁ := hB y hy
    have h₂ := hB z hz
    rw [hs y] at h₁
    rw [hs z] at h₂
    have hsum : (χ y + χ z)^2 ≤ 4*B := by
      linarith only [h₁,h₂,sq_nonneg (χ y - χ z)]
    rw [he',mul_pow]
    exact (mul_le_mul hsum (pow_le_pow_left₀ (abs_nonneg _) hd 2)
      (sq_nonneg _) ((sq_nonneg _).trans hsum)).trans_eq (by ring)

/-- Local geometric estimate for Proposition 5.3 and Lemma 5.2.
The profile contribution is weighted at each site. The additive
fourth-order error is summed using the size of the support. -/
theorem grad_local (hg : Prescribed G) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (hQ : Perturbation.Supported (d := d) r Q)
    (p : V d L → ℝ) (hp : ∀ y, p y ∈ Set.Icc (0:ℝ) 1) :
    gradOsc G j x Q ∈ Set.Icc (0:ℝ) 1 ∧
    gradOsc G j x Q ≤ 16*(r:ℝ)/G.q ∧
    Match.onSupport Q (G.χsq j x) (gradOsc G j x Q) ∧
    gradOsc G j x Q ^ 2 * (∑ y ∈ Q, p y) ≤ ∑ y ∈ Q, gradFee r G j x p y := by
  obtain ⟨hi,hl,hon,hs⟩ := gradOsc_bounds hg hj hx hQ
  refine ⟨hi,hl,hon,?_⟩
  let t := 8*(r:ℝ)/G.q
  let F := faceLayer d L G.q (G.sideAt j) x
  let N := ∑ y ∈ Q, Match.ind (y ∈ F)
  let A := (8*4^r : ℝ)*t^2
  have hN : 0 ≤ N :=
    Finset.sum_nonneg (s := Q) fun y _ => Match.ind_nonnegative (y ∈ F)
  have hcost : 0 ≤ 8*t^4*N := mul_nonneg (by positivity) hN
  have hsq (a : V d L) (ha : a ∈ Q) :
      gradOsc G j x Q ^ 2 ≤ A * G.χsq j x a + 8*t^4*N := by
    let B := 2 * ((4:ℝ)^r * G.χsq j x a) + 2*t^2*N
    have hB (y : V d L) (hy : y ∈ Q) : G.χsq j x y ≤ B :=
      profile_bound_on_support hg hj hx hQ ha hy
    refine (hs B hB).trans_eq ?_
    unfold B A t
    ring
  have hterm (a : V d L) (ha : a ∈ Q) :
      gradOsc G j x Q ^ 2 * p a ≤ A * (G.χsq j x a * p a) + 8*t^4*N := by
    refine (mul_le_mul_of_nonneg_right (hsq a ha) (hp a).1).trans ?_
    rw [add_mul,mul_assoc A]
    exact add_le_add le_rfl (mul_le_of_le_one_right hcost (hp a).2)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  change _ ≤ ∑ a ∈ Q, (A * (G.χsq j x a * p a) +
    8*(r:ℝ)*t^4 * Match.ind (a ∈ F))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  change (Q.card:ℝ) * (8*t^4*N) ≤ 8*(r:ℝ)*t^4*N
  have hcard : (Q.card:ℝ) ≤ r := Nat.cast_le.mpr hQ.1
  exact (mul_le_mul_of_nonneg_right hcard hcost).trans_eq (by ring)

end FromZero.Record
