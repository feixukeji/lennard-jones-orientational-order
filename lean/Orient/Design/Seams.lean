import Orient.Design.Selection

noncomputable section
open LJ LJ.Local LJ.Exp Set
open scoped Classical
namespace Orient.Concrete

-- (4.1), (3.1) reference period in the fitted orientation.
def torus (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) : Period :=
  let L := a.M j*l
  ⟨if 0 < L then L else 1, angle (a.R j) p ν, by split <;> first | assumption | exact one_pos⟩
-- (4.1) centred fundamental square of supplied labels.
def square (M : ℕ) :=
  let i := Finset.Ico (-((M/2:ℕ):ℤ)) ((M:ℤ)-↑(M/2))
  i ×ˢ i
-- (6.2)–(6.3) the four choices of supplied labels.
def supplied (R : ℕ) (o t : Bool) :=
  (square (100*R)).filter fun v => (o = false ∨ R ≤ rad v) ∧ (t = true ∨ rad v < 5*R)
-- (6.2)–(6.3) scaled displacement and inverse transformation.
def physical (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (u : Patch) (v : Lattice) :=
  motion (a.R j) l p ν v + (Real.sqrt a.β)⁻¹ • rotP (angle (a.R j) p ν) (u v)
-- (6.2)–(6.3) supplied fields in the small-gradient part, with unordered lifted core.
def sewing (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel)
    (o t : Bool) (X : Cloud) (u : Patch) (D : Cloud) :=
  let R := a.R j
  let q := if t then torus a j l p ν else p
  let V := supplied R o t
  let Y := physical a j l p ν u
  let P : Cloud := V.image fun v => (q.wrap (Y v),∅)
  let A := D.image fun x => (q.wrap x.1,x.2)
  let ζ := min (a.η/4) (l*a.τ/1000)
  (∀ v ∉ V, u v = 0) ∧
  (o = false → D = ∅) ∧ (∀ x ∈ D, inside R Y x.1) ∧
  X = P ∪ A ∧ X.card = V.card + D.card ∧
  (∀ v ∈ V, ‖u v‖ ≤ a.C*Real.sqrt a.β*(R:ℝ)^(1/8:ℝ)) ∧
  (∀ v ∈ V, ∀ w ∈ V, ∀ b : Lattice,
    hex (w-v+(100*R : ℕ) • b) = 1 → ‖u v-u w‖ ≤ Real.sqrt a.β*ζ)
-- (6.3) sum over distinct supplied lifts. The remaining unordered core is forced.
def pinMass (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (X : Cloud) :=
  ∑' u : {u : Patch // ∃ D, sewing a j (l j) p ν true true X u D},
    Real.exp (-pinEnergy (a.R j) (Run.periodField (a.M j) u.val))
-- (6.5) arguments on 3R/2 ≤ r < 19R/4.
def middle (a : Params) (j : ℕ) (_ : Period) (_ : Channel) (u : Patch) :=
  ((box (5*a.R j)).filter fun v => 3*a.R j ≤ 2*rad v ∧ 4*rad v < 19*a.R j).toList.flatMap
    fun v => (List.range (a.topBit j+1)).flatMap fun k => scaled a u v k
-- (6.5) positive supports op, ip, ot, it restricted to the small-gradient seams.
def seams (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  let l := r.spacing j
  let q := torus r.a j l p ν
  {e : Seam | sewing r.a j l p ν e.oldCore e.periodic e.physical e.field e.core ∧
    e.supplied = (supplied (r.a.R j) e.oldCore e.periodic).card ∧
    (if e.periodic then
      if e.oldCore then r.sectorOK j q e.physical ∧ r.bad j q e.physical ∧ 0 < r.W j q e.physical
      else r.complete j l (r.a.M j) (Run.periodField (r.a.M j) e.field) ≠ ⊤
    else 0 < r.gamma j p ν e.physical ∧
      (if e.oldCore then 0 < r.old j p ν e.physical else r.refill j p ν e.physical = 1))}

end Orient.Concrete
