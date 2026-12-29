-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoundSetup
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
    {X Y : Occupation d L} {M K : ℝ}

/-- Lemma 5.2. Combine the gradient, path and insertion bounds.
The quarter profile absorbs the factor three in the path estimate,
and the count contribution retains its factor `ε`. -/
theorem block_arithmetic {d : Dim} {S L R P J N α β H K ε a e : ℝ}
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hH : 1 ≤ H)
    (hε : ε ∈ Set.Icc (0:ℝ) 1)
    {A D : ℝ} (h₁ : R^2*A ≤ D / S^2 * L^d.toNat)
    (h₂ : a ≤ P * (α*A + β * (3 * (1/4 * J))))
    (h₃ : e ≤ P * (β * (K * (J+N)))) :
    R^2 * (H*a + ε*e) ≤ P * ((H*α*D) / S^2 * L^d.toNat +
      (β*(H+K))*R^2 * (J+ε*N)) := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hpath : 3 * (1/4 * J) ≤ J + ε*N := by
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hε.1 hN)
    linarith only [hJ]
  have hinsert : ε * (J+N) ≤ J + ε*N := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hJ hε.2) le_rfl
  have hcost : H * (3 * (1/4 * J)) + K * (ε * (J+N)) ≤
      (H+K) * (J+ε*N) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hpath hH₀)
      (mul_le_mul_of_nonneg_left hinsert hK)
  have hbound := add_le_add (mul_le_mul_of_nonneg_left h₂ hH₀)
    (mul_le_mul_of_nonneg_left h₃ hε.1)
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg R)).trans ?_
  calc
    _ = P * (H*α * (R^2*A) +
        β*R^2 * (H * (3 * (1/4 * J)) + K * (ε * (J+N)))) := by
      ring
    _ ≤ P * (H*α * (D / S^2 * L^d.toNat) +
        β*R^2 * ((H+K) * (J+ε*N))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hH₀ hα))
        (mul_le_mul_of_nonneg_left hcost (mul_nonneg hβ (sq_nonneg R)))) hP
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

/-- Lemma 5.2. Expand the squared block width in `angle_separate`
to extract the response weight. The two displacement contributions
retain their separate exponential coefficients. -/
lemma angle_scaled {v w m a D : ℝ} (hu : 0 < U)
    (hK : 1 ≤ G.steep U b c j * (Layout.gap b j / 12))
    (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hs : |w-v|^2 ≤ m / width G U j ^ 2 + a / width G U j ^ 2)
    (hsmall : G.steep U b c j ^ 2 * (m / width G U j ^ 2) ≤ 1)
    (hD : G.steep U b c j * |w-v| ≤ D) :
    let t := G.angle U b c j false v
    let t' := G.angle U b c j false w
    (t'-t)^2 ≤ G.steep U b c j ^ 2 / G.scale U j ^ (2*d.toNat) *
      (Real.sin t ^ 2 + G.noise U b c j ^ 2) *
      ((64*Real.exp 4/rhoStarConst d^2)*m +
        (64*Real.exp (2*D)/rhoStarConst d^2)*a) := by
  have hw : 0 < width G U j :=
    mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu j) d.toNat)
  have hw₂ : 0 ≤ width G U j ^ 2 := (pow_pos hw 2).le
  have hangle := angle_separate (G := G) (v := v) (v' := w)
    hK hs (div_nonneg hm hw₂) (div_nonneg ha hw₂) hsmall hD
  have hwidth : width G U j ^ 2 =
      rhoStarConst d ^ 2 * G.scale U j ^ (2*d.toNat) := by
    rw [width,mul_pow,← pow_mul,Nat.mul_comm d.toNat 2]
  dsimp only at hangle ⊢
  refine hangle.trans_eq ?_
  rw [hwidth]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end FromZero.Record
