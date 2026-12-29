-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DefectNorm
public import FromZero.Price
public import ExactHubbard.Removal
public import FixedU.RemovalLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Clean
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The physical bond in the ordered nearest-neighbor sum of `Potential.ham`.
The factor one half belongs to the sum over ordered pairs. -/
def bond (U : ℝ) (x y : V d L) : Op d L :=
  bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y

lemma ham_eq_bonds (Z : Potential d L) (U : ℝ) :
    Z.ham U = (U : ℂ) • D d L + total (Z.short + Z.tail) + ((1 : ℂ)/2) •
      ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
        bond (d := d) U x y else 0 := rfl

/-- Both parts of the physical bond are polynomials in charge-neutral
bilinears supported on the two endpoints. -/
lemma bond_local (U : ℝ) (x y : V d L) :
    LocalOn ({x,y} : SetOfSites d L) (bond (d := d) U x y) := by
  have hx : x ∈ ({x,y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x,y} : SetOfSites d L) := by simp
  unfold bond
  refine .sub ?_ (.smul _ (LocalOn.singletOp_mem hx hy))
  unfold bondHopD
  exact LocalOn.pinch (d := d)
    (.neg (.finset_sum _ _ fun _ _ => .add (.gen hx hy) (.gen hy hx)))

lemma bond_outside (U : ℝ) (x y : V d L) :
    OutsideCommute {x,y} (bond (d := d) U x y) :=
  (bond_local (d := d) U x y).outside

lemma bond_electrons (U : ℝ) (x y : V d L) :
    Commute (bond (d := d) U x y) (localElectrons {x,y}) :=
  (bond_local (d := d) U x y).electrons

/-- The singlet preserves every local doublon count, including counts
on supports other than the endpoints of the bond. -/
lemma singlet_doublons (x y : V d L) (S : SetOfSites d L) :
    Commute (singletOp x y) (localDoublons (d := d) S) := by
  rw [commute_localDoublons_iff]
  exact Pair.all_projectors (d := d) x y S

lemma bond_doublons (U : ℝ) (x y : V d L) :
    Commute (bond (d := d) U x y) (localDoublons {x,y}) := by
  unfold bond
  exact (commute_localDoublons_bondHopD (d := d) x y).sub_left
    ((singlet_doublons (d := d) x y {x,y}).smul_left _)

/-- The hopping contributes at most four and the exchange contribution
retains its full coupling dependence. -/
lemma bond_onorm_le (U : ℝ) (x y : V d L) :
    onorm (d := d) (bond (d := d) U x y) ≤ 4 + |exchangeJ U| * 13 := by
  unfold bond onorm
  rw [map_sub,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (onorm_bondHopD_le (d := d) x y)
    (mul_le_mul_of_nonneg_left (Pair.singlet_size (d := d) x y) (abs_nonneg _))

lemma bond_norm {U : ℝ} (hu : 4 ≤ U) (x y : V d L) :
    onorm (d := d) (bond (d := d) U x y) ≤ 17 := by
  have hp : 0 < U := by linarith
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hp
  have hj1 : exchangeJ U ≤ 1 := (div_le_one hp).mpr hu
  refine (bond_onorm_le (d := d) U x y).trans ?_
  rw [abs_of_pos hj]
  linarith only [hj1]

end Clean

end FromZero
