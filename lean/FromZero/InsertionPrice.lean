-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.KernelMass
public import FromZero.SplicePenalty
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

private lemma insertion_penalty_zero
    {A : Type} [Fintype A] [DecidableEq A]
    (W : Weights A) (u : Defect A) (z : A)
    (X : Config A) (π : Pairs A)
    (hm : ¬ (u.1 = false ∧ u.2 ∈ marks X π))
    (hp : ∀ p ∈ π, ¬ (u = (false, p.1) ∨ u = (true, p.2))) :
    penalty W u z X π = 0 := by
  unfold penalty
  rw [ite_eq_right hm, zero_add]
  exact Finset.sum_eq_zero (fun p hp' => ite_eq_right (hp p hp'))

private lemma insertion_sum_penalty_le
    {A : Type} [Fintype A] [DecidableEq A]
    (W : Weights A) (T : ℝ) (hT : 0 ≤ T)
    (hrow : ∀ x, (∑ z, W.w x z) ≤ T)
    (hcol : ∀ y, (∑ z, W.w z y) ≤ T)
    {X : Config A} {π : Pairs A} (hπ : Valid X π)
    (u : Defect A) :
    (∑ z, penalty W u z X π) ≤ 2 * T := by
  rcases u with ⟨b, a⟩
  cases b
  · by_cases hpair : ∃ y, (a, y) ∈ π
    · obtain ⟨y, hy⟩ := hpair
      calc
        (∑ z, penalty W (false, a) z X π) =
            ∑ z, (W.w z y + W.w a z) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact penalty_hole W z hπ hy
        _ = (∑ z, W.w z y) + ∑ z, W.w a z :=
          Finset.sum_add_distrib
        _ ≤ T + T := add_le_add (hcol y) (hrow a)
        _ = 2 * T := by ring
    · by_cases hm : a ∈ marks X π
      · calc
          (∑ z, penalty W (false, a) z X π) =
              ∑ z, W.w a z := by
            apply Finset.sum_congr rfl
            intro z hz
            exact penalty_mark W z hm
          _ ≤ T := hrow a
          _ ≤ 2 * T := by linarith
      · have hz : ∀ z, penalty W (false, a) z X π = 0 := by
          intro z
          apply insertion_penalty_zero W (false, a) z X π
          · simpa using hm
          · intro p hp he
            rcases he with he | he
            · apply hpair
              refine ⟨p.2, ?_⟩
              have ha : a = p.1 := congrArg Prod.snd he
              simpa only [ha, Prod.eta] using hp
            · have hbad : (false : Bool) = true := congrArg Prod.fst he
              cases hbad
        calc
          (∑ z, penalty W (false, a) z X π) = 0 :=
            Finset.sum_eq_zero (fun z _ => hz z)
          _ ≤ 2 * T := by linarith
  · by_cases hpair : ∃ x, (x, a) ∈ π
    · obtain ⟨x, hx⟩ := hpair
      calc
        (∑ z, penalty W (true, a) z X π) =
            ∑ z, (W.w z a + W.w x z) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact penalty_double W z hπ hx
        _ = (∑ z, W.w z a) + ∑ z, W.w x z :=
          Finset.sum_add_distrib
        _ ≤ T + T := add_le_add (hcol a) (hrow x)
        _ = 2 * T := by ring
    · have hz : ∀ z, penalty W (true, a) z X π = 0 := by
        intro z
        apply insertion_penalty_zero W (true, a) z X π
        · simp
        · intro p hp he
          rcases he with he | he
          · have hbad : (true : Bool) = false := congrArg Prod.fst he
            cases hbad
          · apply hpair
            refine ⟨p.1, ?_⟩
            have ha : a = p.2 := congrArg Prod.snd he
            simpa only [ha, Prod.eta] using hp
      calc
        (∑ z, penalty W (true, a) z X π) = 0 :=
          Finset.sum_eq_zero (fun z _ => hz z)
        _ ≤ 2 * T := by linarith

theorem summed_penalty (d : Dim) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L),
      ∀ X : Config (V d L), ∀ π, Valid X π → ∀ u,
        (∑ z, penalty (law (d := d) s) u z X π) ≤ M := by
  obtain ⟨T, hT, hmass⟩ := kernel_mass d
  refine ⟨2 * T, by positivity, ?_⟩
  intro L hL s X π hπ u
  have hrow : ∀ x : V d L,
      (∑ z, (law (d := d) s).w x z) ≤ T := by
    intro x
    exact hmass L x
  have hcol : ∀ y : V d L,
      (∑ z, (law (d := d) s).w z y) ≤ T := by
    intro y
    calc
      (∑ z, (law (d := d) s).w z y) =
          ∑ z, (law (d := d) s).w y z := by
        apply Finset.sum_congr rfl
        intro z hz
        exact kernel_symm (distance_comm (d := d)) z y
      _ ≤ T := hrow y
  exact insertion_sum_penalty_le (law (d := d) s) T hT.le hrow hcol hπ u

end FromZero.Match
