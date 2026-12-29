-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FreshMean
public import FromZero.StepDistribution
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X T : Config A}
    {R : Rule A} {π τ : Pairs A}

lemma stable_left (hr : R.valid X) (hτ : Valid (X \ R.prior) τ) (T : Config A) :
    RestStable (X \ R.S) T (fun π => grow R.S R.prior π τ = T) := by
  intro π hπ he
  subst T
  have hc := (grow_properties hr hπ hτ).2.2.1
  refine ⟨hc,fun q hq => grow_local _ _ π τ _ τ ?_ ?_⟩
  · intro u hu v
    exact or_congr (incident_combine hπ hc hq hu v) Iff.rfl
  exact fun _ hu _ h => grow_mem_of_linked hr hπ hτ h hu

lemma stable_right (hr : R.valid X) (hπ : Valid (X \ R.S) π) (T : Config A) :
    RestStable (X \ R.prior) T (fun τ => grow R.S R.prior π τ = T) := by
  intro τ hτ he
  subst T
  have hc := (grow_properties hr hπ hτ).2.2.2.1
  refine ⟨hc,fun q hq => grow_local _ _ π τ π _ ?_ ?_⟩
  · intro u hu v
    exact or_congr Iff.rfl (incident_combine hτ hc hq hu v)
  exact fun _ hu _ h => grow_mem_of_linked hr hπ hτ h hu

lemma fresh_variable {Y V₀ : Config A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (t : Bool) (U : Pairs A → Config A)
    (hsub : ∀ π, Valid (Y \ V₀) π → V₀ ⊆ U π)
    (hst : ∀ T, RestStable (Y \ V₀) T (fun π => U π = T))
    (f : Config A → Pairs A → Pairs A → ℝ) :
    mean W (Y \ V₀) t (fun π => f (U π) (innerPart (U π) π) (outerPart (U π) π)) =
      mean W (Y \ V₀) t (fun π =>
        mean W (Y \ U π) t (f (U π) (innerPart (U π) π))) := by
  have hsum (g : Config A → Pairs A → ℝ) :
      mean W (Y \ V₀) t (fun π => g (U π) π) =
        ∑ T : Config A, mean W (Y \ V₀) t (fun π => if U π = T then g T π else 0) := by
    simp only [mean,mul_ite,mul_zero,← Finset.sum_div]
    rw [Finset.sum_comm]
    simp
  rw [hsum (fun T π => f T (innerPart T π) (outerPart T π)),
    hsum (fun T π => mean W (Y \ T) t (f T (innerPart T π)))]
  refine Finset.sum_congr rfl fun T _ => ?_
  refine (fresh_mean hw hs t (hst T) (f T)).trans ?_
  rw [mean_by_mass,mean_by_mass]
  refine Finset.sum_congr rfl fun π hπ => ?_
  by_cases he : U π = T
  · have hv : V₀ ⊆ T := he ▸ hsub _ (Finset.mem_filter.mp hπ).2
    have hu : (Y \ V₀) \ T = Y \ T := by
      ext u
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun h' => h.2 (hv h')⟩,h.2⟩⟩
    rw [hu]
  simp [he]

lemma mean_congr_valid (W : Weights A) (Y : Config A) (t : Bool)
    {f g : Pairs A → ℝ} (h : ∀ π, Valid Y π → f π = g π) :
    mean W Y t f = mean W Y t g := by
  rw [mean_by_mass,mean_by_mass]
  exact Finset.sum_congr rfl fun π hπ => congrArg (_ * ·) (h _ (Finset.mem_filter.mp hπ).2)

lemma mean_swap (W : Weights A) (X Y : Config A) (t v : Bool)
    (f : Pairs A → Pairs A → ℝ) :
    mean W X t (fun π => mean W Y v (f π)) =
      mean W Y v (fun τ => mean W X t (fun π => f π τ)) := by
  simp only [mean_by_mass,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem fresh_left (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (f : Config A → Pairs A → Pairs A → Pairs A → ℝ) :
    stepMean W X R (fun π τ T => f T τ (innerPart T π) (outerPart T π)) =
      stepMean W X R (fun π τ T => mean W (X \ T) R.a (f T τ (innerPart T π))) := by
  unfold stepMean
  rw [mean_swap,mean_swap (X := X \ R.S)]
  refine mean_congr_valid W _ _ fun τ hτ => ?_
  exact fresh_variable (Y := X) (V₀ := R.S) hw hs R.a (fun π => grow R.S R.prior π τ)
    (fun _ _ => Finset.subset_union_left) (stable_left hr hτ) (fun T => f T τ)

theorem fresh_right (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (f : Config A → Pairs A → Pairs A → Pairs A → ℝ) :
    stepMean W X R (fun π τ T => f T π (innerPart T τ) (outerPart T τ)) =
      stepMean W X R (fun π τ T => mean W (X \ T) R.b (f T π (innerPart T τ))) := by
  unfold stepMean
  refine mean_congr_valid W _ _ fun π hπ => ?_
  exact fresh_variable (Y := X) (V₀ := R.prior) hw hs R.b (grow R.S R.prior π)
    (fun _ _ => hr.1.trans Finset.subset_union_left) (stable_right hr hπ) (fun T => f T π)

end FromZero.Match
