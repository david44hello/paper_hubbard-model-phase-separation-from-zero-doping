-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairGain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

/-- The gain and the cleaning estimate use the same distribution of
pairs. The count at a diagonal seed is bounded by its total mass. -/
theorem joint_cleaning (hu : 0 < U) (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hs : (surfaceSeeds I (seed G U b c t)).bounded)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hc : cleaning Z U μ ε κ K (surfaceSeeds I (seed G U b c t)) ψ) :
    U/10 * (avg (d := d) ψ (selected I) + avg (d := d) ψ (Jcost G U b c t)) ≤
      defectExcess Z U μ ψ +
        K * ((κ^2 + ε*exchangeJ U) * countMean (d := d) (surfaceSeeds I (seed G U b c t))
          ψ (seed G U b c t) +
          2 * ε * exchangeJ U * (∑ z, (surfaceSeeds I (seed G U b c t)).base z)) := by
  let s := surfaceSeeds I (seed G U b c t)
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  have h₁ := mul_le_mul_of_nonneg_left (avg_gain I hs hh hψ)
    (by positivity : 0 ≤ U/2)
  have h₂ := mul_le_mul_of_nonneg_left (diagonal_count hs hh hψ hn)
    (by positivity : 0 ≤ K * ε * exchangeJ U)
  dsimp only [cleaning] at hc
  have h₃ := cleanCount_avg s ψ (κ^2 + ε * exchangeJ U) (ε * exchangeJ U)
  change _ - _ - K * avg (d := d) ψ _ ≤ _ at hc
  rw [hn,one_pow,mul_one,mul_one,h₃] at hc
  change _ - _ - K * ((κ^2 + ε * exchangeJ U) * countMean (d := d) s ψ
    (seed G U b c t) + ε * exchangeJ U * countMean (d := d) s ψ s.base) ≤ _ at hc
  unfold defectExcess
  unfold stoppedMean avg at h₁
  unfold s at hc
  unfold avg
  linarith only [hc,h₁,h₂]

lemma avg_seed (G : Layout d L) (U b c : ℝ) (t : G.Record) (I : SetOfSites d L)
    (ψ : Vec d L) :
    countMean (d := d) (surfaceSeeds I (seed G U b c t)) ψ (seed G U b c t) =
      avg (d := d) ψ (fun X => count (bare (d := d)) (defects (d := d) X)
        (seed G U b c t)) := by
  simp only [Clean.countMean,count_eq_bare]

lemma avg_seed_price {δ a : ℝ} (hc : Record.seedPrice G U b c ε δ a)
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ) :
    ((G.scale U 0 ^ 2)⁻¹ + ε * polaronR d U ^ (-d.toReal)) *
      avg (d := d) ψ (fun X => count (bare (d := d)) (defects (d := d) X)
        (seed G U b c t)) ≤
      δ * (G.scale U 0 ^ (d.toNat-1) * avg (d := d) ψ (P G U t) +
        polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c t)) + a*h := by
  rw [← avg_times,← avg_times,← avg_times,← avg_plus,← avg_times,
    ← avg_constant hn (a*h),← avg_plus]
  refine avg_mono_on fun X hx => ?_
  have hcard : X.card = torusSites d L - h := by_contra fun h => hx (hψ X h)
  have ha := charge_allowed hh hcard
  have he := hc t ht X ha.1 (fun h => hx (hs X h))
  rw [ha.2,Nat.add_sub_cancel_left] at he
  exact he

end FromZero.Leaf
