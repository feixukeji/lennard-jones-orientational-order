import Order.WallVariation

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q r R : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M L m : ℕ} {D : Finset Lattice}
    {I : Finset (TestIndex b m)} {ζ : Lattice → ℝ} {a : Params}

lemma wall_line (a : Params) (n : ℕ) (J : Finset (TestIndex b m)) (u w : InputVec b) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ J, G.fee a n j (u+t • w))
      (G.wallDrive a n J u w) 0 := by
  exact HasDerivAt.fun_sum fun j _ =>
    (Mod.Line.along (x := u) (G.fee_bound a n j).1.contDiffAt w).first

lemma graph_wall_drive (hb : 0 < a.b) (openP : G.openAt s M) (size : narrow D M)
    (live : D.Nonempty) (hr : 2*R ≤ M) (hs : 4*r ≤ R)
    (safe : Block.Protected D R ζ) (full : G.allTests s D R r I)
    (p₀ : Block.Frame D L) (n : ℕ) (u w : InputVec b) (Y Z : Field L)
    (supp : ∀ t : ℝ, G.supported s D ζ ((flatten b).symm (t • w))) (tz : p₀.Supported ζ Z)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (align' : ∀ t : ℝ, ∀ v ∈ D,
      G.readPatch s ((flatten b).symm (u+t • w)) v = (Y+t • Z) (p₀.atSite v)) :
    G.wallDrive a n (nearTests I r) u w =
      Mod.wallDrive a n (Mod.nearWalls L m r) (Mod.pack L Y) (Mod.pack L Z) := by
  rw [p₀.wall_restrict safe hs a m n _ tz]
  let S := Block.wallSet D R r m
  have drive (j : Lattice × Block.WallCode m) :
      HasDerivAt (fun t : ℝ => Mod.single a n (p₀.placeWall j) (Y+t • Z))
        (fderiv ℝ (Mod.penalty (Radial.join n)) (Mod.wallOp a (p₀.placeWall j) (Mod.pack L Y))
          (Mod.argument a (p₀.placeWall j) Z)) 0 := by
    simp only [Mod.single,Mod.wallOp,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,map_add,map_smul]
    exact (Mod.Line.along (x := Mod.argument a (p₀.placeWall j) Y)
      (Mod.penalty_smooth (Radial.join_mem n)).contDiffAt (Mod.argument a (p₀.placeWall j) Z)).first
  have left := (G.wall_line a n (nearTests I r) u w).sub_const
    (∑ j ∈ nearTests I r, G.fee a n j u)
  have right := (HasDerivAt.fun_sum (u := S) fun j _ => drive j).sub_const
    (∑ j ∈ S, Mod.single a n (p₀.placeWall j) Y)
  exact left.unique (right.congr_of_eventuallyEq (.of_forall fun t =>
    G.wall_variation hb openP size live hr hs safe full p₀ n u _ Y _ (supp t) align (align' t)))

end Orient.Vib.Pinned.Net
