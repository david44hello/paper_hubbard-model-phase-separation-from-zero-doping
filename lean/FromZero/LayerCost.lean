-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SplitLayer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}


variable {n : ℕ} {R : Recorded d L n}

lemma short_avg (hz : Z.good U C ε r) (f : Ensemble d L) (S : SetOfSites d L) :
    |f.avg (Z.short S)| ≤ onorm (d := d) (Z.short S) * ∑ x ∈ S, count f x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    ExactHubbard.Leaf.cost_defects S (Z.short S) (hz.2.1 S)
      (hz.2.2.2.2.2.2.1 S).2.2.2 (f.v i)
  rw [← Finset.mul_sum,Finset.sum_comm (t := S)] at h
  simp only [count,Ensemble.avg,← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

def localRate (d : Dim) (C : ℝ) := (Circuit.shortSupportCap d:ℝ)*C

lemma short_at (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.short S) else 0) ≤
      localRate d C * exchangeJ U := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hw : weight 0 Z.short ≤ (Circuit.shortSupportCap d:ℝ) * (C * exchangeJ U) := by
    have hs := hz.2.2.2.2.2.2.1
    refine Circuit.short_weight_le (mul_nonneg hc.le hj.le) ?_ (fun S => (hs S).2.1)
    intro S hn
    exact ⟨le_of_not_gt (fun h => hn ((hs S).1 h)),(hz.1 S).1 hn⟩
  simpa only [zero_mul,Real.exp_zero,one_mul,localRate,mul_assoc] using weight_at hw x

lemma touches_bound (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (hs : expandTwo (d := d) A ⊆ B) (f : Ensemble d L) :
    |touches Z U f A| ≤
      localRate d C / polaronR d U^d.toNat * (∑ x ∈ B, count f x) +
        ε * regionVol (d := d) U A := by
  have hb := short_sum A B (fun S => onorm (d := d) (Z.short S)) (count f)
    (localRate d C * exchangeJ U) (fun _ => onorm_nonneg _) (count_nn f)
    (by
      intro S hd hn
      obtain ⟨x,hx,ha⟩ := Finset.not_disjoint_iff.mp hd
      have h : Z.short S ≠ 0 := fun he => hn (by simp [he,onorm])
      have hT := connected_small _ (le_of_not_gt fun hh => h ((hz.2.2.2.2.2.2.1 S).1 hh))
        ((hz.1 S).1 h) hx
      exact fun y hy => hs (Finset.mem_biUnion.mpr ⟨x,ha,hT hy⟩))
    (fun x _ => short_at hz hu hc x)
  have ht := touch_sum A (fun S => onorm (d := d) (Z.tail S)) (ε * exchangeJ U)
    (fun _ => onorm_nonneg _) (fun x _ => hz.2.2.2.2.2.2.2.2 x)
  have h := mul_le_mul_of_nonneg_left (add_le_add hb ht) (sq_nonneg (polaronR d U))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.trans_eq ?_))
  · rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    split
    · simp
    rw [termPrice,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (short_avg hz f S) (avg_abs f _))) (sq_nonneg _)
  rw [regionVol,← Join.scaled_volume d hu (localRate d C),← Join.scaled_volume d hu (A.card:ℝ)]
  ring

theorem project_layer (hz : Z.good U C ε r) (hu : 24 ≤ U) (hc : 0 < C) (hm : 0 ≤ μ)
    (hl : 3 ≤ L) (h : f.RecordedBy R) (hs : expandTwo (d := d) A ⊆ B)
    (ha : exchangeDensity d.toNat - background d U ≤ ε) :
    Restore.projectedEnergy R U (exchangeDensity d.toNat) μ A ≤
      layerEnergy Z U μ f A + 2 * ε * regionVol (d := d) U A +
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons B) +
      localRate d C / polaronR d U^d.toNat * (∑ x ∈ B, count f x) := by
  have hp : 0 < U := by linarith
  have hb := Restore.incident_cost (by linarith : 4 ≤ U) hl h hs
  have ht := (abs_le.mp (touches_bound hz hp hc hs f)).1
  have hv := Restore.site_comparison hu hm h (exchangeDensity d.toNat) (background d U) 0
    (fun _ => by simp; positivity) A
  have hε := mul_le_mul_of_nonneg_right ha (show 0 ≤ regionVol (d := d) U A from
    div_nonneg (Nat.cast_nonneg _) (pow_pos (HubbardSurface.polaronR_pos d hp) _).le)
  unfold Restore.projectedEnergy layerEnergy
  linarith only [hv,hb,ht,hε]

end FromZero.Patch
