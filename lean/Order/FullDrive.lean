import Order.LocalDrift
import Order.GraphSplit
import Order.DriveVariation

/-! Testing the massive graph energy in one protected square. -/
noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Block

variable {b : Record} {p : Period} {y : b.Space} {l q r R T H t : ℝ} {G : Net b p y l q}
    {s : G.Sites} {m M L N n k : ℕ} {I : Finset (TestIndex b m)} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {a : Params} {U : Correction} {v : Copies b}
    {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

set_option maxHeartbeats 800000 in
lemma full_drive (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : 150*M ≤ G.distance s)
    (openP : G.openAt s M) (size : narrow D M) (live : D.Nonempty)
    (hr : 8*listRadius a*r ≤ M) (safe : Protected D (4*listRadius a*r) ζ)
    (full : G.allTests s D (4*listRadius a*r) r I) (read : G.Reads D s f E)
    (p₀ : Frame D L) (mar : Margin a l) (reg : Regular a.η H U)
    (hb : 1 ≤ listRadius a) (pr : 1 ≤ r) (base : 0 < a.b)
    (big : R ≤ 2^n/(2*l)) (small : r ≤ 2^n/(2*l)) (cut : r ≤ 2^n) (le : M ≤ L)
    (path : MassPath (G.lattice (G.smoothEnergy false a U R T v n) a k I)) (ht : 0 < t)
    (z : InputVec b) (P : Patch) :
    let w := variation D f E ζ P
    let Y := placed p₀ f E z
    let J := Mod.shortLevels a L r
    fderiv ℝ (massive (G.lattice (G.smoothEnergy false a U R T v n) a k I) t) z w =
      fderiv ℝ (Mod.nearEnergy a U l r J) Y (p₀.testField ζ P) +
      p₀.wallWork a m k r ζ P (Mod.pack L Y) + 2*t*⟪w,z⟫ +
        tested ζ P (G.outerValues a U R r n k I D f E z) := by
  intro w Y J
  have total := (Mod.Line.along (x := z) (path.smooth t ht).1.contDiffAt w).first
  have left := local_drift (R := R) hl pin fixed deep openP size live hr safe full read
    p₀ mar reg hb pr base k z P
  have right := G.outer_line mar reg R r n k I z w
  have cost := (left.fun_add right).fun_add ((Mod.square_line z w).first.const_mul t)
  simp only [massive,G.split_graph big small cut hb (hr.trans (Nat.cast_le.mpr le))] at total
  rw [total.unique cost,real_inner_comm z w,← mul_assoc t,mul_comm t 2]
  rw [add_right_comm _ (G.outerForce ..)]
  exact congrArg (_ + ·) (G.outer_test a U R r n k I D f E z ζ P)

end Orient.Vib.Pinned.Net
