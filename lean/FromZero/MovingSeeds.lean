-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PickLoss
public import FromZero.InitialAddition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X : Config A} {π : Pairs A}
    {s : Seeds A} {u : Defect A} {z : A}

def movedPairRate (s : Seeds A) (u : Defect A) (z : A) (p : A × A) :=
  s.pair (movePair u z p).1 (movePair u z p).2

def movedMarkRate (s : Seeds A) (u : Defect A) (z x : A) :=
  s.single (moveSite u z false x)

def endpoint (u : Defect A) (p : A × A) := u = (false,p.1) ∨ u = (true,p.2)

def pairFee (s : Seeds A) (u : Defect A) (π : Pairs A) :=
  ∑ p ∈ π, s.pair p.1 p.2 * ind (endpoint u p)

def markFee (s : Seeds A) (u : Defect A) (X : Config A) (π : Pairs A) :=
  s.single u.2 * ind (u.1 = false ∧ u.2 ∈ marks X π)

omit [Fintype A] in
lemma moved_site_cases (hz : (u.1,z) ∉ X) {b : Bool} {x : A} (hx : (b,x) ∈ X) :
    moveSite u z b x = x ∨ (u = (b,x) ∧ moveSite u z b x = z) := by
  by_cases h : u = (b,x)
  · subst u
    simp [moveSite_eq]
  left
  by_cases hb : b = u.1
  · have h₁ : x ≠ u.2 := fun he => h (Prod.ext hb.symm he.symm)
    have h₂ : x ≠ z := fun he => hz (by simpa only [hb,he] using hx)
    simp [moveSite_eq,hb,Equiv.swap_apply_def,h₁,h₂]
  simp [moveSite_eq,hb]

lemma ber_same {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    1 - (Real.sqrt (a*a) + Real.sqrt ((1-a)*(1-a))) = 0 := by
  rw [bernoulli_loss_eq ha ha]
  ring

lemma mark_change {dist : A → A → ℝ} {n r : ℕ} {C κ : ℝ}
    (hs : s.good n r dist C κ) (hm : nearMove dist r X u z) (π : Pairs A) :
    berLoss (marks X π) s.single (movedMarkRate s u z) ≤ 2*κ^2 * markFee s u X π := by
  refine (berLoss_le _ _ _ hs.1.1 (fun x => hs.1.1 (moveSite u z false x))).trans ?_
  have he : markFee s u X π =
      ∑ x ∈ marks X π, if u = (false,x) then s.single x else 0 := by
    rcases u with ⟨_|_,v⟩ <;> simp [markFee,ind]
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  rcases moved_site_cases hm.2.1 h₀ with h|⟨h,hz⟩
  · rw [h,ber_same (hs.1.1 x)]
    apply mul_nonneg (by positivity)
    split
    · exact (hs.1.1 x).1
    exact le_rfl
  rw [hz,ite_eq_left h]
  subst u
  exact berLoss_mark (hs.1.1 x) (hs.1.1 z) (hs.2.2.1 x z hm.2.2)

def pairFactor (n r : ℕ) (C : ℝ) :=
  1 + C * (1+(r:ℝ))^(2*n+2) * (1+(r:ℝ))^(2*n+2)

lemma pair_change {dist : A → A → ℝ} {n r : ℕ} {C κ : ℝ}
    (hn : ∀ x y, 0 ≤ dist x y) (hd : ∀ x, dist x x = 0)
    (hs : s.good n r dist C κ) (hc : 0 < C)
    (hm : nearMove dist r X u z) (hπ : Valid X π) :
    berLoss π (fun p => s.pair p.1 p.2) (movedPairRate s u z) ≤
      pairFactor n r C * pairFee s u π := by
  refine (berLoss_le π (fun p => s.pair p.1 p.2) (movedPairRate s u z) (fun p => hs.1.2 p.1 p.2)
    (fun p => hs.1.2 (movePair u z p).1 (movePair u z p).2)).trans ?_
  rw [pairFee,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hx := cluster_pair_ends hπ hp
  have ha := moved_site_cases hm.2.1 hx.1
  have hb := moved_site_cases hm.2.1 hx.2
  by_cases he : endpoint u p
  · rw [show ind (endpoint u p) = 1 by simp [ind,he],mul_one,pairFactor]
    apply berLoss_pair (K := C * (1+(r:ℝ))^(2*n+2) * (1+(r:ℝ))^(2*n+2)) (hs.1.2 p.1 p.2) (hs.1.2 (movePair u z p).1 (movePair u z p).2)
    have hnear {i x} (h : (i,x) ∈ X) : dist x (moveSite u z i x) ≤ r := by
      rcases moved_site_cases hm.2.1 h with h|⟨hu,hz⟩
      · rw [h,hd]; exact Nat.cast_nonneg _
      rw [hz]
      subst u
      exact hm.2.2
    have hbound {i x} (h : (i,x) ∈ X) :
        (1+dist x (moveSite u z i x))^(2*n+2) ≤ (1+(r:ℝ))^(2*n+2) :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (hn _ _)) (add_le_add le_rfl (hnear h)) _
    refine (hs.2.2.2.2.1 p.1 p.2 (movePair u z p).1 (movePair u z p).2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hbound hx.1) hc.le) (hbound hx.2)
        (pow_nonneg (add_nonneg zero_le_one (hn _ _)) _) (by positivity)) (hs.1.2 _ _).1
  have h₁ := ha.resolve_right (fun h => he (Or.inl h.1))
  have h₂ := hb.resolve_right (fun h => he (Or.inr h.1))
  simp only [movedPairRate,movePair,h₁,h₂,ber_same (hs.1.2 p.1 p.2),ind,ite_eq_right he,
    mul_zero,le_refl]

end FromZero.Match
