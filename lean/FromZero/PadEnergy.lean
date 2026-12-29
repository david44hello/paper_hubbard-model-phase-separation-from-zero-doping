-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Ground
public import FixedU.HPad
public import WeakExchange.PadLimit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace

section FinitePadding

variable {d : Dim} {L M h : ℕ} [NeZero L] [NeZero M] {U : ℝ}

/-- Filling each new site with one electron preserves the hole sector. -/
lemma padVec_mem_sectorH (hLM : L < M) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) :
    HPad.padVec (Pad.place d hLM) ψ ∈ sectorH d M h := by
  let e : V d L ↪ V d M := Pad.place d hLM
  have hcardL : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  have hcardM : Fintype.card (V d M) = torusSites d M := card_site d.toNat M
  have hsites : torusSites d L ≤ torusSites d M :=
    Nat.pow_le_pow_left hLM.le d.toNat
  have hm := HPad.padVec_mem_electronSector e hψ
  rw [hcardL,hcardM,show (torusSites d L - h) + (torusSites d M - torusSites d L) =
    torusSites d M - h by omega] at hm
  exact hm

/-- The absolute energy error of the explicit extension is controlled by
the deleted bonds. This estimate also holds for unnormalized vectors. -/
lemma abs_expect_padVec_loss (hLM : L < M) (U : ℝ) (ψ : Vec d L) :
    |expect (hubbardModelOp (torusGraph d.toNat M) U)
        (HPad.padVec (Pad.place d hLM) ψ) -
      expect (hubbardModelOp (torusGraph d.toNat L) U) ψ| ≤
        4 * (d.toNat : ℝ) * Pad.loss d L 0 * ‖ψ‖ ^ 2 := by
  let e : V d L ↪ V d M := Pad.place d hLM
  let H := torusGraph d.toNat M
  let G := torusGraph d.toNat L
  let K : SimpleGraph (V d L) := H.comap e
  have hK : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y) := fun _ _ => Iff.rfl
  let _ : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  rw [HPad.expect_hubbardModelOp_padVec e H K hK U ψ]
  have hdel := HPad.abs_expect_hubbardModelOp_sub_le K G
    (fun _ _ => Pad.induced_sub hLM) U ψ
  have hlost := Pad.lost_bonds hLM 0 K hK
  refine hdel.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hlost (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  push_cast
  ring

/-- The same explicit padded unit vector satisfies the two-sided surface
estimate for every value of the interaction. -/
theorem padVec_energy (hLM : L < M) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (h1 : ‖ψ‖ = 1) :
    HPad.padVec (Pad.place d hLM) ψ ∈ sectorH d M h ∧
    ‖HPad.padVec (Pad.place d hLM) ψ‖ = 1 ∧
    ∀ U : ℝ,
      |expect (hubbardModelOp (torusGraph d.toNat M) U)
          (HPad.padVec (Pad.place d hLM) ψ) -
        expect (hubbardModelOp (torusGraph d.toNat L) U) ψ| ≤
          padConst d * (L : ℝ) ^ (d.toNat - 1) := by
  refine ⟨padVec_mem_sectorH hLM hh hψ,
    (HPad.padVec_norm (Pad.place d hLM) ψ).trans h1,fun U => ?_⟩
  have he := abs_expect_padVec_loss (d := d) hLM U ψ
  rw [h1,one_pow,mul_one] at he
  refine he.trans ?_
  refine (mul_le_mul_of_nonneg_left (HPad.loss_zero_le d L)
    (show 0 ≤ 4 * (d.toNat : ℝ) by positivity)).trans_eq ?_
  unfold padConst
  ring

/-- The realized conjugation transports the expectation of every vector. -/
lemma realization_expect {Z : Potential d M} {Y : RotationAt d M}
    {C : ℝ} {depth : ℕ} (hy : Realization (d := d) Y Z U C depth)
    (χ : Vec d M) :
    expect (Z.ham U) (Y χ) =
      expect (hubbardModelOp (torusGraph d.toNat M) U) χ := by
  let A := hubbardModelOp (torusGraph d.toNat M) U
  have heq : conjugate Y A (Y χ) = Y (A χ) := by
    change Y (A (Y.symm (Y χ))) = _
    rw [Y.symm_apply_apply]
  rw [← hy.2.1]
  change expect (conjugate Y A) (Y χ) = expect A χ
  unfold expect
  rw [heq,Y.inner_map_map]

/-- After rotation on the larger torus the padded ground vector is a
unit vector in the same hole sector. Its energy is compared with the
ground energy on the original torus. -/
theorem rotated_padVec_of_ground (hLM : L < M) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hg : IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ) {Z : Potential d M} {Y : RotationAt d M}
    {C : ℝ} {depth : ℕ} (hy : Realization (d := d) Y Z U C depth) :
    Y (HPad.padVec (Pad.place d hLM) ψ) ∈ sectorH d M h ∧
    ‖Y (HPad.padVec (Pad.place d hLM) ψ)‖ = 1 ∧
    |expect (Z.ham U) (Y (HPad.padVec (Pad.place d hLM) ψ)) - rawH d L U h| ≤
      4 * (d.toNat : ℝ) * Pad.loss d L 0 := by
  let e : V d L ↪ V d M := Pad.place d hLM
  let χ : Vec d M := HPad.padVec e ψ
  have hsec : χ ∈ sectorH d M h := padVec_mem_sectorH hLM hh hg.1
  have hn : ‖χ‖ = 1 := (HPad.padVec_norm e ψ).trans hg.2.1
  refine ⟨(hy.2.2.1 _ χ).mpr hsec,(Y.norm_map χ).trans hn,?_⟩
  rw [realization_expect hy,raw_actual U hh,← hg.2.2]
  simpa only [hg.2.1,one_pow,mul_one] using abs_expect_padVec_loss (d := d) hLM U ψ

/-- Express the grand cost on side M using the finite-sector energy on
side L. Both the energy difference and the change in background are
measured per site of the original torus. -/
lemma grandCost_reference {Z : Potential d M} {χ : Vec d M} (h1 : ‖χ‖ = 1) :
    grandCost Z U h χ = polaronR d U ^ 2 * torusSites d L *
      ((hubExcess d U L h - initial d U * holeDensity d L h +
        (rawHub d U L 0 - rawE d U 0)) +
      ((expect (Z.ham U) χ - rawH d L U h) / (torusSites d L : ℝ) -
        rawE d U 0 * ((torusSites d M : ℝ) / torusSites d L - 1))) := by
  have hN : (torusSites d L : ℝ) ≠ 0 := (torusSites_pos_real d).ne'
  rw [grandCost,h1,hubExcess_eq_rawHub,rawHub_eq,rawH,torusE_eq]
  unfold mZero initial holeDensity
  field_simp
  ring

end FinitePadding

/-- The two contributions to the padding error per original site. -/
def paddingError (d : Dim) (U : ℝ) (L M : ℕ) : ℝ :=
  4 * (d.toNat : ℝ) * (Pad.loss d L 0 / torusSites d L) +
    |rawE d U 0 * ((torusSites d M : ℝ) / torusSites d L - 1)|

/-- At fixed period both the deleted-bond contribution and the extra
background volume vanish in the thermodynamic limit. -/
lemma paddingError_limit (d : Dim) (U : ℝ) {N : ℕ} (hn : 0 < N) :
    Tendsto (fun L : ℕ => paddingError d U L (Pad.nextSide N L))
      atTop (𝓝 0) := by
  have hs := (Pad.loss_ratio d 0).const_mul (4 * (d.toNat : ℝ))
  have hv := ((Pad.volume_ratio d hn).sub_const 1).const_mul (rawE d U 0)
  simpa only [paddingError,sub_self,mul_zero,abs_zero,add_zero] using hs.add hv.abs

variable {d : Dim} {U r m : ℝ}

/-- Finite-volume grand-cost bound for the rotated explicit extension.
The original density enters the sector term, so no change of density
is needed in the ray hypothesis. -/
theorem grandCost_padVec_le {L M h : ℕ} [NeZero L] [NeZero M]
    (hLM : L < M) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hg : IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ) {Z : Potential d M} {Y : RotationAt d M}
    {C : ℝ} {depth : ℕ} (hy : Realization (d := d) Y Z U C depth) :
    |grandCost Z U h (Y (HPad.padVec (Pad.place d hLM) ψ))| ≤
      polaronR d U ^ 2 * torusSites d L *
        (|hubExcess d U L h - initial d U * holeDensity d L h| +
          |rawHub d U L 0 - rawE d U 0| + paddingError d U L M) := by
  obtain ⟨_,hn,he⟩ := rotated_padVec_of_ground hLM hh hg hy
  have hN := torusSites_pos_real d (L := L)
  have hR : 0 ≤ polaronR d U ^ 2 * (torusSites d L : ℝ) :=
    mul_nonneg (sq_nonneg _) hN.le
  rw [grandCost_reference (L := L) hn,abs_mul,abs_of_nonneg hR]
  refine mul_le_mul_of_nonneg_left ?_ hR
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
  unfold paddingError
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div,abs_of_pos hN,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hN.le

/-- Uniform small grand cost after padding to the next even multiple
of a fixed period and rotating there. One side threshold works for
every ground vector at every density in the closed ray. -/
theorem uniform_rotated_pad (hu : 0 < U) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (ha : Ray (hubEnergy d U) m r) {N : ℕ} (hn : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ [NeZero (Pad.nextSide N L)],
      IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, holeDensity d L h ≤ r →
      ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
        (sectorH d L h) ψ →
      ∀ Z : Potential d (Pad.nextSide N L), ∀ Y : RotationAt d (Pad.nextSide N L),
      ∀ C depth, Realization (d := d) Y Z U C depth →
        |grandCost Z U h (Y (HPad.padVec (Pad.place d (Pad.side_lt hn L)) ψ))| ≤
          δ * volume d U (Pad.nextSide N L) := by
  have hp := HubbardSurface.polaronR_pos d hu
  let η := δ / (3 * polaronR d U ^ 2 * polaronR d U ^ d.toNat)
  have he : 0 < η := by unfold η; positivity
  filter_upwards [uniform_sector (thermoH d U hu) hr.2 ha he,
    bulk_zero_limit d hu he,
    (paddingError_limit d U hn).eventually (gt_mem_nhds he)] with L hc hb hpad
  intro instL instM hev h hh hd ψ hg Z Y C depth hy
  have hLM := Pad.side_lt hn L
  have hcost := grandCost_padVec_le hLM hh hg hy
  rw [ray_slope hr.1 ha] at hcost
  have hsites : (torusSites d L : ℝ) ≤ torusSites d (Pad.nextSide N L) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left hLM.le d.toNat)
  have hvol : volume d U L ≤ volume d U (Pad.nextSide N L) := by
    unfold volume
    exact div_le_div_of_nonneg_right hsites (pow_pos hp _).le
  have hsmall : paddingError d U L (Pad.nextSide N L) ≤ η := le_of_lt hpad
  refine hcost.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hc hev h hh hd) (hb hev)) hsmall) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol hδ.le)
  unfold volume η
  exact le_of_eq (by field_simp; ring)

/-- The density-law specialization allows the period and the requested
tolerance to be chosen after the interaction strength. -/
theorem padded_ground_in_band (h : DensityLaw d) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, ∀ N : ℕ, ∀ hn : 0 < N, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ [NeZero (Pad.nextSide N L)],
      IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν) * critical d U →
      ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
        (sectorH d L h) ψ →
      ∀ Z : Potential d (Pad.nextSide N L), ∀ Y : RotationAt d (Pad.nextSide N L),
      ∀ C depth, Realization (d := d) Y Z U C depth →
        |grandCost Z U h (Y (HPad.padVec (Pad.place d (Pad.side_lt hn L)) ψ))| ≤
          δ * volume d U (Pad.nextSide N L) := by
  filter_upwards [h ν hν hν',critical_eventually d,eventually_gt_atTop (0:ℝ)]
    with U hU hc hu
  intro N hn δ hδ
  obtain ⟨m,hm⟩ := hU.2
  exact uniform_rotated_pad hu ⟨mul_pos (sub_pos.mpr hν') hc.1,
    (mul_le_of_le_one_left hc.1.le (by linarith)).trans hc.2⟩ hm hn hδ

end FromZero
