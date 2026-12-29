-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Cleaning
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
namespace Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def n (X : Occupation d L) (i : ℕ) (a : V d L) :=
  count (bare (d := d)) (defects (d := d) X) (G.χsq i a)

def u (U : ℝ) (X : Occupation d L) (i : ℕ) (a : V d L) :=
  n G X i a / (rhoStarConst d * G.scale U i ^ d.toNat)

/-- At positive indices the two tags are full and neither. At index zero
we use low for occupied and negative for void. Unread cells have tag none. -/
def fine (m : Mark) := m = .thin ∨ m = .high ∨ m = .low ∨ m = .negative
def permitted (j : ℕ) (m : Mark) := m = .full ∨ if j = 0 then fine m else m = .neither

def cells (s : G.Record) (P : Mark → Prop) :=
  (G.centers 0).filter fun x => P (G.tag s 0 x)
def N (s : G.Record) := cells G s fine
def F (s : G.Record) := G.centers 0 \ N G s
def mixed (s : G.Record) := cells G s (fun m => m = .thin ∨ m = .high)
def occupied (s : G.Record) := cells G s (· = .low)
def voids (s : G.Record) := cells G s (· = .negative)
def few (s : G.Record) := occupied G s ∪ voids G s
def nonfull (s : G.Record) (i : ℕ) (a : V d L) :=
  G.tag s i a ≠ .none ∧ G.tag s i a ≠ .full

def close (s : G.Record) (i : ℕ) (a : V d L) :=
  ∃ x ∈ N G s, ∃ y ∈ cube G.q x, ∃ z ∈ cube (G.sideAt i) a,
    2 * torusMaxDist y z ≤ G.sideAt i

def due (s : G.Record) (i : ℕ) (a : V d L) :=
  G.active s i a ∧ (G.tag s i a = .neither ∨ close G s i a)

def assign (s t : G.Record) (j : ℕ) (A : SetOfSites d L) :=
  ∀ i : Fin (G.k+1), ∀ y, if i.val = j ∧ y ∈ A then
    s i y = .none ∧ permitted j (t i y) else t i y = s i y

def advance (s t : G.Record) : Prop :=
  ∃ i a, due G s i a ∧ (∀ j x, due G s j x → G.order (i,a) ≤ G.order (j,x)) ∧
    assign G s t (i-1) (G.centers (i-1) ∩ cube (G.sideAt i) a)

def terminal (s : G.Record) :=
  (∃ t, assign G (fun _ _ => .none) t G.k (G.centers G.k) ∧
    Relation.ReflTransGen (advance G) t s) ∧ ∀ i a, ¬due G s i a

def leaves := Finset.univ.filter (terminal G)

def ramp (t : ℝ) := Real.pi/2 * min 1 (max 0 t)

def factor (U b c₅ : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) (m : Mark) :=
  let v := u G U X i a
  let α := G.angle U b c₅ i false v
  let β := ramp (8*v/b - 1)
  let γ := ramp (32*n G X i a - 1)
  match m with
  | .none => 1
  | .full => Real.cos α
  | .neither => Real.sin α
  | .thin => if v < 3/2 then Real.sin α * Real.sin β else 0
  | .high => if 3/2 ≤ v then Real.sin α * Real.sin β else 0
  | .low => Real.sin α * Real.cos β * Real.sin γ
  | .negative => Real.sin α * Real.cos β * Real.cos γ

def amp (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :=
  ∏ i : Fin (G.k+1), ∏ a ∈ G.centers i, factor G U b c₅ i a X (s i a)

def branch (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) :=
  weighted (d := d) (amp G U b c₅ s) ψ

def pay (U : ℝ) (s : G.Record) (X : Occupation d L) (A : SetOfSites d L) : ℝ :=
  (∑ x ∈ A ∩ mixed G s, (1 + u G U X 0 x)) +
  (∑ x ∈ A ∩ F G s, ∑ y ∈ A ∩ few G s, ind (torusMaxDist x y ≤ G.q)) +
    ((A ∩ occupied G s).card : ℝ) / G.scale U 0 ^ d.toNat

def P (U : ℝ) (s : G.Record) (X : Occupation d L) := pay G U s X (G.centers 0)
def contour (s : G.Record) :=
  mixed G s ∪ occupied G s ∪
    ((F G s).filter fun x => ∃ y ∈ few G s, torusMaxDist x y ≤ G.q)

def thick (A : SetOfSites d L) (r : ℕ) :=
  (G.centers 0).filter fun x => ∃ y ∈ A, torusMaxDist x y ≤ r*G.q

def decay (A : SetOfSites d L) (p : ℕ) (x : V d L) : ℝ :=
  if A.Nonempty then ((1 + (Whitney.torusDist (d := d) A x : ℝ) / G.q)^p)⁻¹ else 0

def profile (i : ℕ) (a : V d L) := decay G (G.support i a) (2*d.toNat+2)

def seed (U b c₅ : ℝ) (s : G.Record) (x : V d L) :=
  decay G ((N G s).biUnion (cube G.q)) (d.toNat+2) x / G.scale U 0 ^ (d.toNat+2) +
    (Real.sqrt U)⁻¹ * ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
      if s i a = .none then 0 else
        G.steep U b c₅ i ^ 2 / G.scale U i ^ (2*d.toNat) *
          (ind (s i a ≠ .full) + G.noise U b c₅ i ^ 2) * profile G i a x

def Jcost (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :=
  pathCost (bare (d := d)) (defects (d := d) X) (seed G U b c₅ s)

def interiorVolume (U : ℝ) (s : G.Record) : ℝ :=
  G.scale U 0 ^ d.toNat * (F G s \ thick G (N G s) G.M).card

def standard (U : ℝ) :=
  4 ∣ L ∧ G.growth U ∧ 20 ≤ G.M ∧ 1 ≤ G.scale U 0 ∧
    (1 ≤ G.k → 4*((G.M:ℝ)+4) * G.scale U 0 ≤ G.scale U 1)

def ContourBound (U b c C Cs : ℝ) (s : G.Record) (X : Occupation d L) : Prop :=
  let scale := G.scale U 0
  let cost := P G U s X
  (∀ i ≤ G.k, ∀ a ∈ G.centers i, nonfull G s i a → 1/2 ≤ u G U X i a →
    c * Layout.gap b i * G.scale U i ^ (d.toNat-1) ≤
      scale^(d.toNat-1) * pay G U s X (G.baseSet i a)) ∧
  (∀ i ≤ G.k, ∀ a ∈ G.centers i, G.expanded s i a →
    (∃ y ∈ G.centers (i-1), y ∈ cube (G.sideAt i) a ∧ 1/2 ≤ u G U X (i-1) y) →
      1 ≤ pay G U s X (G.triple i a)) ∧
  (∀ r : ℕ, 1 ≤ r →
    ((F G s ∩ thick G (N G s) r).card : ℝ) ≤ C*r^d.toNat*cost ∧
    ((thick G (contour G s) r).card : ℝ) ≤ C*r^d.toNat*scale^d.toNat*cost) ∧
  ∀ i ≤ G.k,
    (∑ a ∈ G.centers i, if nonfull G s i a then
      count (bare (d := d)) (defects (d := d) X) (profile G i a) else 0) ≤
      C * (∑ x ∈ N G s, n G X 0 x) + Cs / Layout.gap b i * G.scale U i * cost

def ContourLaw (d : Dim) : Prop :=
  ∃ b₀ c C : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ ∃ Cs : ℝ → ℝ,
    Monotone Cs ∧ (∀ t, 0 < Cs t) ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∀ c₅ : ℝ, 0 < c₅ → ∀ U : ℝ, 4 ≤ U →
    ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, standard G U →
    ∀ s ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c₅ s X ≠ 0 →
      ContourBound G U b c C (Cs (G.scale U 0)) s X

end Labels

end FromZero
