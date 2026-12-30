import Order.TestWork
import Order.WallTesting

/-! On walls meeting the cutoff the relative test and both endpoints
come from the same lattice stencil. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M N top : ℕ} {R r K : ℝ} {ζ : Lattice → ℝ}

lemma wall_estimate {a : Params} (p : Frame D M) (q : Frame D N)
    (hs : 4*r ≤ R) (safe : Protected D R ζ) (hk : 0 < K)
    (lip : ∀ v w, |ζ v-ζ w| ≤ K*distance v w)
    (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 384 ≤ a.b^2*a.β) (hm : 8*2^top ≤ M)
    (n : ℕ) (z : Sample (Mod.dim M) (Mod.dim N)) :
    let P := difference p q z
    let u := components D P
    let X := p.multipliers a top n z.1
    let Y := q.multipliers a top n z.2
    0 ≤ (p.wallWork a top n r ζ P z.1 - q.wallWork a top n r ζ P z.2) +
      (64*K^2)*(∑ i, 90720*(X i+Y i)*(u i)^2) := by
  intro P u X Y
  let S := wallSet D R r top
  let J := Lattice × WallCode top
  let f : J → Vec 4 := fun j => Mod.wallOp a (p.placeWall j) z.1
  let g : J → Vec 4 := fun j => Mod.wallOp a (q.placeWall j) z.2
  let A : J → Index D → Vec 4 := fun j i => Mod.argument a (p.placeWall j) (p.basis i)
  let B (i) := 90720*(X i+Y i)
  have unit (j : J) (_ : j ∈ S) (i : Index D) : ‖A j i‖ ≤ 1 := by
    have e := (Mod.atom_unit (p.site i) (unitPlane_norm (slot D i).2)).2
    have h := Mod.unit_argument hb ht hβ hm (p.placeWall j) e
    simpa only [Mod.wallOp,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using! h
  have inc (j : J) (hj : j ∈ S) (i : Index D) (ne : A j i ≠ 0) :
      p.placeWall j ∈ Mod.incident (p.site i) top ∧ q.placeWall j ∈ Mod.incident (q.site i) top :=
    ⟨p.wall_incident a j i ne,q.wall_incident a j i
      (by rw [← p.wall_basis q hs a hj]; exact ne)⟩
  have rows := Mod.short_wall_rows (a := a) (S := S) p.twice q.twice
    (by positivity : 0 ≤ 64*K^2) n z.1 z.2 p.placeWall q.placeWall p.wall_inj q.wall_inj
    (p.wall_oscillation hs safe hk lip) (q.wall_oscillation hs safe hk lip) A unit inc
  have chord (j : J) (hj : j ∈ S) : f j - g j = ∑ i, u i • A j i := by
    let U := (Mod.pack M).symm z.1
    let V := (Mod.pack N).symm z.2
    have agree (v) (hv : v ∈ D) : (U - p.extend P) (p.atSite v) = V (q.atSite v) := by
      rw [Pi.sub_apply,p.extend_on P hv]
      exact sub_sub_cancel _ _
    have e := p.wall_read q hs a agree hj
    change Mod.argument a (p.placeWall j) U - Mod.argument a (q.placeWall j) V = _
    rw [← e,map_sub,sub_sub_cancel]
    simp only [Frame.extend,Frame.vector,map_sum,map_smul]
    rfl
  have h := Mod.wall_testing S f g A n (cutoff D ζ) u B chord rows
  let F := fun w : J → Vec 4 =>
    ∑ j ∈ S, fderiv ℝ (Mod.penalty (Radial.join n)) (w j)
      (∑ i, (cutoff D ζ i ^ 2 * u i) • A j i)
  have left : p.wallWork a top n r ζ P z.1 = F f := by
    rw [Frame.wallWork,p.wall_restrict safe hs _ _ _ _ (T := p.testField ζ P)
      (p.supported_test ζ (p.extend P))]
    exact sum_congr rfl fun j _ => congrArg
      (fderiv ℝ (Mod.penalty (Radial.join n)) (f j)) (p.expand_test ζ P _ a)
  have right : q.wallWork a top n r ζ P z.2 = F g := by
    rw [Frame.wallWork,q.wall_restrict safe hs _ _ _ _ (T := q.testField ζ P)
      (q.supported_test ζ (q.extend P))]
    refine sum_congr rfl fun j hj => ?_
    rw [q.expand_test]
    simp only [← p.wall_basis q hs a hj]
    rfl
  rw [left,right]
  exact h

end Orient.Vib.Block
