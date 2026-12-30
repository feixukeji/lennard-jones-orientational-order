import Order.GraphTail

/-! The derivatives in the common variables. The tests may have
nonzero mean; only their support and the protected collar are used. -/
noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Block

variable {b : Record} {p : Period} {y : b.Space} {l q r R H : ℝ} {G : Net b p y l q}
    {s : G.Sites} {m M L N : ℕ} {I : Finset (TestIndex b m)} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {a : Params} {U : Correction}
    {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

lemma local_drift (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : 150*M ≤ G.distance s)
    (openP : G.openAt s M) (size : narrow D M) (live : D.Nonempty)
    (hr : 8*listRadius a*r ≤ M) (safe : Protected D (4*listRadius a*r) ζ)
    (full : G.allTests s D (4*listRadius a*r) r I) (read : G.Reads D s f E)
    (p₀ : Frame D L) (mar : Margin a l) (reg : Regular a.η H U)
    (hb : 1 ≤ listRadius a) (pr : 1 ≤ r) (base : 0 < a.b)
    (k : ℕ) (z : InputVec b) (P : Patch) :
    let w := variation D f E ζ P
    let Y := placed p₀ f E z
    let J := Mod.shortLevels a L r
    HasDerivAt (fun t : ℝ => G.shortPart a U R r J (z+t • w) +
      (∑ i ∈ nearTests I r, G.fee a k i (z+t • w)))
      (fderiv ℝ (Mod.nearEnergy a U l r J) Y (p₀.testField ζ P) +
        p₀.wallWork a m k r ζ P (Mod.pack L Y)) 0 := by
  intro w Y J
  let Z := p₀.testField ζ P
  have move := variation_line openP size.sub read p₀ z ζ P
  have align := placed_read read p₀ z
  have tz : p₀.Supported ζ Z := p₀.supported_test ζ _
  have room : 2*(4*listRadius a*r) ≤ M := by linarith only [hr]
  have width : 4*r ≤ 4*listRadius a*r := by
    linarith only [le_mul_of_one_le_left (zero_le_one.trans pr) hb]
  have wall := G.graph_wall_drive base openP size live room width safe full p₀ k z w Y Z
    (fun t => (move t).1) tz align (fun t => (move t).2)
  have drive := (Mod.Line.along (x := Y) (Mod.near_smooth
    (r := r) (S := J) mar reg).contDiffAt Z).first
  rw [Frame.wallWork,← wall]
  refine HasDerivAt.fun_add ?_ (G.wall_line a k (nearTests I r) z w)
  refine ((drive.sub_const (Mod.nearEnergy a U l r J Y)).add_const
    (G.shortPart a U R r J z)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact sub_eq_iff_eq_add.mp (G.chart_increment hl pin fixed deep openP size hr safe p₀
    mar reg hb pr J (fun _ hj => (mem_filter.mp hj).2) z _ Y (t • Z) (move t).1
    (fun j h => by rw [Pi.smul_apply,tz j h,smul_zero]) align (move t).2)

end Orient.Vib.Pinned.Net
