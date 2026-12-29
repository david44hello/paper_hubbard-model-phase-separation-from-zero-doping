-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BlockMotion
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

lemma width_pos (G : Layout d L) (hu : 0 < U) (j : ℕ) : 0 < width G U j :=
  mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (div_pos (Nat.cast_pos.mpr (side_pos G j))
    (HubbardSurface.polaronR_pos d hu)) _)

lemma difference_u (G : Layout d L) (U : ℝ) (X Y : Occupation d L) (j : ℕ) (x : V d L) :
    u G U Y j x - u G U X j x = (n G Y j x - n G X j x) / width G U j := by
  rw [u,u,← sub_div]
  rfl

theorem scaled_split (hu : 0 < U) (hg : Prescribed G) (h : profileControl r M K G)
    (hj : j ≤ G.k) (hx : x ∈ G.centers j) (ha : allowed (defects (d := d) X))
    (hQ : Perturbation.Supported (d := d) r Q) (he : changes (d := d) Q q X Y) :
    let v := u G U X j x
    let w := u G U Y j x
    |w-v| ≤ excursionBound r M / width G U j ∧
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ rough r G ∧ m ≤ ∑ y ∈ Q, gradAt r G j x X y ∧
      (n G Y j x - n G X j x)^2 ≤ M * (m + pathSum r G j x X Q q) ∧
      |w-v|^2 ≤ M*m / width G U j ^ 2 + M*pathSum r G j x X Q q / width G U j ^ 2 := by
  obtain ⟨h₀,m,hm,hm',h₁,h₂⟩ := count_split hg h hj hx ha hQ he
  have hw := width_pos G hu j
  dsimp only
  rw [difference_u,abs_div,abs_of_pos hw]
  refine ⟨div_le_div_of_nonneg_right h₀ hw.le,m,hm,hm',h₁,h₂,?_⟩
  rw [div_pow,sq_abs,← add_div,← mul_add]
  exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)

lemma mainAngle_same (G : Layout d L) (U b c : ℝ) (j : ℕ) (x : V d L)
    (V W : Occupation d L) (h : defects (d := d) V = defects (d := d) W) :
    mainAngle G U b c j x V = mainAngle G U b c j x W := by simp [mainAngle,u,n,h]

lemma mainAngle_flat (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hg : Prescribed G) (h : profileControl r M K G) (hj : j ≤ G.k)
    (hx : x ∈ G.centers j) (ha : allowed (defects (d := d) X))
    (hr : readyAt G r U b c M S j)
    (hv : u G U X j x < 1/2 ∨ 4 < u G U X j x) :
    coversAngle (d := d) r (mainAngle G U b c j x) X (fun _ => 0) (fun _ => 0) := by
  intro Q hQ q Y he
  have hp := (scaled_split hu hg h hj hx ha hQ he).1.trans hr.2.2.2.1
  have heq : mainAngle G U b c j x X = mainAngle G U b c j x Y :=
    flat_ends hb hv hp
  simp [heq]

end FromZero.Record
