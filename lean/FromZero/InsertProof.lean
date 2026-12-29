-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedReduction
public import FromZero.StartUnion
public import FromZero.SeedComparison
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

lemma touch_local {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {K : ℝ} {X B : Config (V d L)} {z : V d L} (hk : 0 < K)
    (hs : s.bounded) (hb : addition (distance (d := d)) r X B) (hz : z ∈ holes B)
    (hseed : ∀ a b z : V d L, distance (d := d) a z ≤ r → distance (d := d) b z ≤ r →
      s.pair a b ≤ K*s.base z ∧
      (∀ x, s.single a ≤ K*singleCost (d := d) s z x ∧
        s.pair x b ≤ K*singleCost (d := d) s z x) ∧
      ∀ x y, s.pair a y ≤ K*pairCost (d := d) s z (x,y) ∧
        s.pair x b ≤ K*pairCost (d := d) s z (x,y))
    {π τ : Pairs (V d L)} (hπ' : Valid X π) (hτ' : Valid (X ∪ B) τ) (hkeep : Keeps B τ π) :
    touchProb (law (d := d) s) (X ∪ B) B τ ≤ 2*(r:ℝ)*K * atHit (d := d) s X B z π τ := by
  let W := law (d := d) s
  have h₀ : 0 ≤ s.base z := (hs.2 z z).1
  have hm := singleCost_nonneg (d := d) hs z
  have hp := pairCost_nonneg (d := d) hs z
  have hat : 0 ≤ atHit (d := d) s X B z π τ :=
    seed_allowance_nonneg h₀ hm hp (hitAt_nonneg B τ) X π
  have hdist (v : Defect (V d L)) (hv : v ∈ B) : distance (d := d) v.2 z ≤ r :=
    hb.2.2.2.2 v hv (false,z) (Finset.mem_filter.mp hz).2
  have hi (a b : V d L) (ha : (false,a) ∈ B) (hb : (true,b) ∈ B) :
      s.pair a b ≤ K*s.base z :=
    (hseed a b z (hdist (false,a) ha) (hdist (true,b) hb)).1
  have hh := seed_witness (s := s) hπ' hτ' hkeep hb.1 hb.2.2.1 hk.le h₀ hm hp hi
    (fun a ha => by
      have h := (hseed a a z (hdist (false,a) ha) (hdist (false,a) ha)).2
      exact ⟨fun x => (h.1 x).1,fun x y => (h.2 x y).1⟩)
    (fun b hb => by
      have h := (hseed b b z (hdist (true,b) hb) (hdist (true,b) hb)).2
      exact ⟨fun x => (h.1 x).2,fun x y => (h.2 x y).2⟩)
  rw [mul_assoc (2*(r:ℝ)) K]
  exact (touchProb_le (W := W) (B := B) (Y := X ∪ B) (π := τ) hs hτ' (mul_nonneg hk.le hat) hh.1 hh.2).trans
    (mul_le_mul_of_nonneg_right (size_addition hb) (mul_nonneg hk.le hat))


/-- The initial seed estimate and the growth estimate together,
with one constant for every torus, rule and set of seeds. -/
theorem insertion : FromZero.lemma_3_4 := by
  intro d
  apply insert_from_bound
  intro r hr C₁ hC
  obtain ⟨K,hk,hseed⟩ := seed_comparison d r hC
  obtain ⟨C,hc,hl⟩ := local_law d r hr C₁ hC
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine ⟨(2*(r:ℝ)*K)*C^2,by positivity,?_⟩
  intro L inst s κ hs X B ha hb z hz
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  obtain ⟨F,hF⟩ := projection_of_local hw hs.1 hc (hl L s κ hs X ha) ha hb hz false
  change mean W (X ∪ B) false (touchProb W (X ∪ B) B) ≤
    2*(r:ℝ)*K * C^2 * seedMean (d := d) s X z
  refine seed_projection (d := d) (z := z) (F := F) (X := X) (B := B) hs.1 hb.1 hF (show 0 ≤ 2*(r:ℝ)*K by positivity)
    (touchProb W (X ∪ B) B) ?_
  intro π hπ τ hτ hkeep
  have hπ' : Valid X π := (Finset.mem_filter.mp hπ).2
  have hτ' : Valid (X ∪ B) τ := (Finset.mem_filter.mp hτ).2
  exact touch_local hk hs.1 hb hz (hseed L s κ hs) hπ' hτ' hkeep

end FromZero.Match
