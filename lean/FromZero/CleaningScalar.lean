-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteCost
public import FromZero.SeedLinear
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L h : ℕ} [NeZero L] {s : Seeds (V d L)}
    {ψ : Vec d L} {κ K H U μ ε : ℝ}

def countMean (s : Seeds (V d L)) (ψ : Vec d L) (f : V d L → ℝ) :=
  avg (d := d) ψ (fun X => count (law (d := d) s) (defects (d := d) X) f)

lemma countMean_nonneg (hs : s.bounded) (ψ : Vec d L) {f : V d L → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ countMean (d := d) s ψ f :=
  avg_nonnegative ψ (fun X => count_nonnegative (law (d := d) s) (defects (d := d) X)
    (fun π => (weight_pos _ (kernel_w s) hs _ _ π).le) f hf)

lemma mainError_avg (s : Seeds (V d L)) (ψ : Vec d L) (κ : ℝ) :
    avg (d := d) ψ (mainError (d := d) s κ) =
    stoppedMean (d := d) s ψ + κ^2 * countMean (d := d) s ψ s.single := by
  unfold mainError
  rw [avg_plus,avg_times]
  rfl

lemma tailError_avg (s : Seeds (V d L)) (ψ : Vec d L) :
    avg (d := d) ψ (tailError (d := d) s) =
    stoppedMean (d := d) s ψ + (∑ x, s.base x) * ‖ψ‖^2 +
      (countMean (d := d) s ψ s.single + countMean (d := d) s ψ s.base) := by
  have he : avg (d := d) ψ (fun _ => ∑ x, s.base x) = (∑ x, s.base x) * ‖ψ‖^2 := by
    rw [avg,← Finset.sum_mul,PiLp.norm_sq_eq_of_L2,mul_comm]
  unfold tailError
  simp only [count_add,avg_plus,he,stoppedMean,countMean]

lemma cleanCount_avg (s : Seeds (V d L)) (ψ : Vec d L) (a b : ℝ) :
    avg (d := d) ψ (fun X => count (law (d := d) s) (defects (d := d) X)
      (fun x => a*s.single x + b*s.base x)) =
      a*countMean (d := d) s ψ s.single + b*countMean (d := d) s ψ s.base := by
  simp only [count_add,count_mul,avg_plus,avg_times,countMean]

lemma stoppedMean_nonnegative (hs : s.bounded) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) : 0 ≤ stoppedMean (d := d) s ψ := by
  unfold stoppedMean
  rw [← masked_gain hs hh hψ]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma absorb_costs {U a t D M A B E K H κ : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hK : 0 < K) (hH : 1 ≤ H)
    (hu : 2*(a + K*(H+1)) ≤ U)
    (he : (U-a)*D ≤ E + H*(K*(D+κ^2*M)) + t*(K*(D+A+(M+B)))) :
    U/2*D - K*(H+1)*t*A - K*(H+1)*((κ^2+t)*M+t*B) ≤ E := by
  have h₁ := mul_le_mul_of_nonneg_right hu hD
  have h₂ := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hK.le hD)
  have h₃ := mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hH))
    (mul_nonneg ht.1 (add_nonneg hA (add_nonneg hM hB)))
  have h₄ := mul_nonneg hK.le (mul_nonneg (sq_nonneg κ) hM)
  linarith only [he,h₁,h₂,h₃,h₄]

theorem cleaning_from_shift (hs : s.bounded) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (Z : Potential d L) (hμ : 0 ≤ μ)
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (hK : 0 < K) (hH : 1 ≤ H)
    (hu : 4 ≤ U) (hU : 2*(2*d.toReal + K*(H+1)) ≤ U)
    (he : shift (d := d) s ψ (interactions Z U) ≤
      H * (K * avg (d := d) ψ (mainError (d := d) s κ)) +
      ε*exchangeJ U * (K * avg (d := d) ψ (tailError (d := d) s))) :
    cleaning Z U μ ε κ (K*(H+1)) s ψ := by
  have hp : 0 < U := by linarith only [hu]
  have hj : exchangeJ U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hp.le,(div_le_one hp).mpr hu⟩
  have ht : ε*exchangeJ U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hε.1 hj.1,(mul_le_of_le_one_right hε.1 hj.2).trans hε.2⟩
  have hM := countMean_nonneg hs ψ (f := s.single) (fun x => (hs.1 x).1)
  have hB := countMean_nonneg hs ψ (f := s.base) (fun x => (hs.2 x x).1)
  have hA := mul_nonneg (Finset.sum_nonneg (s := Finset.univ)
    (f := s.base) (fun x _ => (hs.2 x x).1)) (sq_nonneg ‖ψ‖)
  have hD := stoppedMean_nonnegative hs hh hψ
  have h := removal_energy hs hh hψ Z U μ
  rw [mainError_avg,tailError_avg] at he
  have h₀ := absorb_costs (E := expect (tilted Z U μ) ψ -
      groundEnergy (tilted Z U μ) ⊤ * ‖ψ‖^2) (κ := κ)
    hD hM hA hB ht hK hH hU
    (by linarith only [h,he,mul_nonneg (div_nonneg hμ (sq_nonneg (polaronR d U))) hD])
  rw [← cleanCount_avg] at h₀
  unfold cleaning
  dsimp only
  unfold stoppedMean avg at h₀
  linarith only [h₀]

end FromZero.Clean
