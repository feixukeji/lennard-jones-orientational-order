import Order.LocalRows

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {L top : ℕ} {R r K : ℝ} {ζ : Lattice → ℝ}

lemma local_wall_estimate {a : Params} (p : Frame D L)
    (hs : 4*r ≤ R) (safe : Protected D R ζ) (hk : 0 < K)
    (lip : ∀ v w, |ζ v-ζ w| ≤ K*distance v w)
    (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 384 ≤ a.b^2*a.β) (hm : 8*2^top ≤ L)
    (n : ℕ) (X : Field L) (y : Vec (Mod.dim L)) (P : Patch) (w : Plane)
    (rel : ∀ v ∈ D, X (p.atSite v) - P v = (Mod.pack L).symm y (p.atSite v) + w) :
    let u := components D P
    let A := p.wallRows a n top R r X
    let B := p.multipliers a top n y
    0 ≤ (p.wallWork a top n r ζ P (Mod.pack L X) - p.wallWork a top n r ζ P y) +
      (64*K^2)*(∑ i, 90720*(A i+B i)*(u i)^2) := by
  intro u A B
  let S := wallSet D R r top
  let J := Lattice × WallCode top
  let f (x : Vec (Mod.dim L)) (j : J) := Mod.wallOp a (p.placeWall j) x
  let Y (j : J) (i : Index D) := Mod.argument a (p.placeWall j) (p.basis i)
  let H (i : Index D) := 90720*(A i+B i)
  have unit (j : J) (_ : j ∈ S) (i : Index D) : ‖Y j i‖ ≤ 1 := by
    have e := (Mod.atom_unit (p.site i) (unitPlane_norm (slot D i).2)).2
    have h := Mod.unit_argument hb ht hβ hm (p.placeWall j) e
    simpa only [Mod.wallOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using! h
  have rows := Mod.restricted_rows (a := a) (S := S) p.twice (by positivity : 0 ≤ 64*K^2)
    n (Mod.pack L X) y p.placeWall p.wall_inj (p.wall_oscillation hs safe hk lip)
    Y unit (fun j _ i ne => p.wall_incident a j i ne)
  let V := (Mod.pack L).symm y
  have agree (v) (hv : v ∈ D) :
      (X - p.extend P) (p.atSite v) = Vib.shift V w (p.atSite v) := by
    rw [Pi.sub_apply, p.extend_on P hv]
    exact rel v hv
  have shifted (j : Mod.Idx L top) : Mod.argument a j (Vib.shift V w) = Mod.argument a j V := by
    have e := Vib.test_shift (2^j.2.1.val) (List.get_mem _ j.2.2) (periodic V j.1) w
    rw [← periodic_shift] at e
    unfold Mod.argument Mod.wallMap
    rw [smul_apply, smul_apply]
    exact congrArg (fun t => _ • Mod.four t) e
  have chord (j : J) (hj : j ∈ S) :
      f (Mod.pack L X) j - f y j = ∑ i, u i • Y j i := by
    have e := (p.wall_read p hs a agree hj).trans (shifted _)
    change Mod.argument a (p.placeWall j) ((Mod.pack L).symm (Mod.pack L X)) -
      Mod.argument a (p.placeWall j) V = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ← e, map_sub, sub_sub_cancel]
    simp only [Frame.extend, Frame.vector, map_sum, map_smul]
    rfl
  have work (x : Vec (Mod.dim L)) : p.wallWork a top n r ζ P x =
      ∑ j ∈ S, fderiv ℝ (Mod.penalty (Radial.join n)) (f x j)
        (∑ i, (cutoff D ζ i ^ 2 * u i) • Y j i) := by
    rw [Frame.wallWork, p.wall_restrict safe hs _ _ _ _ (T := p.testField ζ P)
      (p.supported_test ζ (p.extend P))]
    exact sum_congr rfl fun j _ => congrArg
      (fderiv ℝ (Mod.penalty (Radial.join n)) (f x j)) (p.expand_test ζ P _ a)
  rw [work, work]
  exact Mod.wall_testing S (f (Mod.pack L X)) (f y) Y n (cutoff D ζ) u H chord rows

end Orient.Vib.Block
