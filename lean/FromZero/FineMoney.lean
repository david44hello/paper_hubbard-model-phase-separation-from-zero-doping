-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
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
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}

/-- Proposition 5.3. Combine the two auxiliary gradient costs with
the common path and insertion costs. Only the gradient contribution
requires the event `E`. -/
theorem fine_arithmetic {R H A D D₀ K M J N ε s a e T B : ℝ}
    (hh : 1 ≤ H) (hk : 0 ≤ K) (ha : 0 ≤ A) (hd : 0 ≤ D) (hd₀ : 0 ≤ D₀)
    (hm : 0 ≤ M) (hj : 0 ≤ J) (hn : 0 ≤ N) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ B) (hb' : B ≤ A + 8192*M) (E : Prop) [Decidable E]
    (h₁ : R^2 * T ≤ if E then (A*D+8192*M*D₀)/s^2 else 0)
    (h₂ : a ≤ 1 * (T + B * (3*(1/4 * J)))) (h₃ : e ≤ 1 * (B * (K*(J+N)))) :
    let F := H * (A * D + 8192 * M * D₀) + (A + 8192 * M) * (H + K)
    R^2 * (H*a + ε*e) ≤ (if E then F/s^2 else 0) + F * (R^2 * (J+ε*N)) := by
  intro F
  have hH : 0 ≤ H := zero_le_one.trans hh
  have hgeom : 0 ≤ H * (A*D + 8192*M*D₀) := by positivity
  have hF₁ : H * (A*D + 8192*M*D₀) ≤ F :=
    le_add_of_nonneg_right (mul_nonneg (hb.trans hb') (add_nonneg hH hk))
  have hF₂ : B * (H+K) ≤ F :=
    (mul_le_mul_of_nonneg_right hb' (add_nonneg hH hk)).trans
      (le_add_of_nonneg_left hgeom)
  have hsmall : H * (R^2 * T) ≤ if E then F/s^2 else 0 := by
    refine (mul_le_mul_of_nonneg_left h₁ hH).trans ?_
    by_cases he : E
    · simp only [ite_eq_left he,← mul_div_assoc]
      exact div_le_div_of_nonneg_right hF₁ (sq_nonneg s)
    · simp [he]
  have hpath : 3 * (1/4 * J) ≤ J + ε*N := by
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hε.1 hn)
    linarith only [hj]
  have hinsert : ε * (J+N) ≤ J + ε*N := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hj hε.2) le_rfl
  have hcost : H * (3 * (1/4 * J)) + K * (ε * (J+N)) ≤
      (H+K) * (J+ε*N) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hpath hH)
      (mul_le_mul_of_nonneg_left hinsert hk)
  have hbound := add_le_add (mul_le_mul_of_nonneg_left h₂ hH)
    (mul_le_mul_of_nonneg_left h₃ hε.1)
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg R)).trans ?_
  calc
    _ = H * (R^2 * T) +
        B*R^2 * (H * (3 * (1/4 * J)) + K * (ε * (J+N))) := by
      ring
    _ ≤ H * (R^2 * T) + B*R^2 * ((H+K) * (J+ε*N)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hcost (mul_nonneg hb (sq_nonneg R)))
    _ = H * (R^2 * T) + B*(H+K) * (R^2 * (J+ε*N)) := by
      ring
    _ ≤ _ := add_le_add hsmall (mul_le_mul_of_nonneg_right hF₂
      (mul_nonneg (sq_nonneg R) (add_nonneg hj (mul_nonneg hε.1 hn))))

/-- The two fine-scale width conditions hold uniformly over all
layouts once the base scale is sufficiently large. -/
lemma fine_eventual (d : Dim) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ S : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, ∀ U : ℝ,
      S ≤ G.scale U 0 → fineCondition G U b := by
  have hρ := Sec1.rhoStarConst_pos d
  have hb₉ : 0 < b/9 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1 / rhoStarConst d),
    eventually_ge_atTop ((1/40:ℝ) / (b/9) / rhoStarConst d)] with S hS h₁ h₂
  intro L _ G U hs
  have hp : S ≤ G.scale U 0 ^ d.toNat :=
    hs.trans (le_self_pow₀ (hS.trans hs) (by cases d <;> decide : d.toNat ≠ 0))
  exact ⟨(div_le_iff₀' hρ).mp (h₁.trans hp),
    (div_le_iff₀' hb₉).mp ((div_le_iff₀' hρ).mp (h₂.trans hp))⟩

/-- At base scale at least one, the auxiliary path coefficient
admits a bound independent of the layout and the scale. -/
lemma fine_path_le (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (hm : 0 < M) (b : ℝ) :
    finePath b M (width G U 0) ≤ (16/b)^2 * M / rhoStarConst d^2 + 8192*M := by
  have hρ := Sec1.rhoStarConst_pos d
  have hw : rhoStarConst d ≤ width G U 0 := by
    rw [width]
    exact le_mul_of_one_le_right hρ.le (one_le_pow₀ hs)
  have hw₂ : rhoStarConst d ^ 2 ≤ width G U 0 ^ 2 :=
    (sq_le_sq₀ hρ.le (width_pos G hu 0).le).mpr hw
  unfold finePath mixRate
  exact add_le_add (div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg _) hm.le) (pow_pos hρ 2) hw₂) le_rfl

end FromZero.Record
