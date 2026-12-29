-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClosedPairs
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X T : Config A} {E : Pairs A → Prop}

def RestStable (X T : Config A) (E : Pairs A → Prop) :=
  ∀ π, Valid X π → E π → ClosedOn T π ∧
    ∀ τ, Valid (X \ T) τ → E (innerPart T π ∪ τ)

lemma rest_exchange_sum [DecidablePred E] (W : Weights A) (t : Bool) (hE : RestStable X T E)
    (f : Pairs A → Pairs A → ℝ) :
    (∑ π ∈ (matchings X).filter E, ∑ τ ∈ matchings (X \ T),
      weight W X t π * weight W (X \ T) t τ * f (innerPart T π) (outerPart T π)) =
    ∑ π ∈ (matchings X).filter E, ∑ τ ∈ matchings (X \ T),
      weight W X t π * weight W (X \ T) t τ * f (innerPart T π) τ := by
  let D := (matchings X).filter E ×ˢ matchings (X \ T)
  let e : Pairs A × Pairs A → Pairs A × Pairs A :=
    fun p => (innerPart T p.1 ∪ p.2,outerPart T p.1)
  have hd (p : Pairs A × Pairs A) (hp : p ∈ D) :
      e p ∈ D ∧ e (e p) = p ∧ innerPart T (e p).1 = innerPart T p.1 ∧
      weight W X t (e p).1 * weight W (X \ T) t (e p).2 =
        weight W X t p.1 * weight W (X \ T) t p.2 := by
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    have hπ : Valid X p.1 := (Finset.mem_filter.mp hp).2
    have hτ : Valid (X \ T) p.2 := (Finset.mem_filter.mp hq).2
    obtain ⟨hc,hr⟩ := hE p.1 hπ he
    obtain ⟨hv,hi,ho⟩ := valid_combine (valid_inner hπ hc) hτ
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hv⟩,hr _ hτ⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,valid_outer hπ hc⟩⟩,?_,hi,weight_resample W t hπ hc hτ⟩
    simp only [e,hi,ho,parts_union]
  rw [← Finset.sum_product',← Finset.sum_product']
  refine Finset.sum_nbij' e e (fun p h => (hd p h).1) (fun p h => (hd p h).1)
    (fun p h => (hd p h).2.1) (fun p h => (hd p h).2.1) ?_
  intro p hp
  obtain ⟨_,_,hi,hw⟩ := hd p hp
  rw [hi,hw]

/-- Conditional on the event and the matching inside T, the matching
outside T has its original law on the complement. -/
theorem fresh_mean [DecidablePred E] (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (t : Bool)
    (hE : RestStable X T E) (f : Pairs A → Pairs A → ℝ) :
    mean W X t (fun π => if E π then f (innerPart T π) (outerPart T π) else 0) =
      mean W X t (fun π => if E π then mean W (X \ T) t (f (innerPart T π)) else 0) := by
  by_cases h : ((matchings X).filter E).Nonempty
  · obtain ⟨π,hπ⟩ := h
    obtain ⟨hπ,he⟩ := Finset.mem_filter.mp hπ
    have hv : Valid X π := (Finset.mem_filter.mp hπ).2
    have hr := valid_outer hv (hE _ hv he).1
    have ha : allowed (X \ T) := by
      have := marks_card hr
      unfold allowed
      omega
    have hz := partition_pos W hw hs ha t
    simp only [mean,mul_ite,mul_zero,← Finset.sum_filter]
    apply congrArg (· / partition W X t)
    apply mul_right_cancel₀ hz.ne'
    rw [Finset.sum_mul,Finset.sum_mul]
    have hr := rest_exchange_sum W t hE f
    simp only [mul_assoc,← Finset.mul_sum,← Finset.sum_mul] at hr
    simp only [mul_assoc,div_mul_cancel₀ _ hz.ne']
    simpa only [partition,mul_comm (f _ _),mul_assoc] using hr
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp only [mean,mul_ite,mul_zero,← Finset.sum_filter,h,Finset.sum_empty]

end FromZero.Match
