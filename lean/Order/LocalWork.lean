import Order.LayerFields
import Order.TestWork

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete Cpl

variable {D : Finset Lattice} {N d e : ℕ}

def netDrift (U : Law d (N*2)) (V : Law e (N*2)) (b : Vec (N*2) →ₗ[ℝ] ℝ)
    (z : Sample d e) : Read N :=
  ((fderiv ℝ U.K z.1).comp U.A.toContinuousLinearMap).toLinearMap -
    ((fderiv ℝ V.K z.2).comp V.A.toContinuousLinearMap).toLinearMap - b

lemma drift_eq (U : Law d (N*2)) (V : Law e (N*2)) (b : Read N)
    (z : Sample d e) (x : Vec (N*2)) :
    drive U V x (b x) z = netDrift U V b z x := rfl

def graphTilt {b : Record} {F : InputVec b → ℝ}
    (P : MassPath F) (t : ℝ) (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b) : Read N :=
  -((innerSL ℝ (P.tilt t)).comp A.toContinuousLinearMap).toLinearMap

lemma graph_tilt {b : Record} {F : InputVec b → ℝ} {t : ℝ}
    (P : MassPath F) (pt : 0 < t) (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b)
    (V : Law e (N*2)) (z : Sample (b.free*2) e) (x : Vec (N*2)) :
    netDrift (P.chart pt A) V (graphTilt P t A) z x =
      fderiv ℝ (massive F t) z.1 (A x) - fderiv ℝ V.K z.2 (V.A x) := by
  have eq : fderiv ℝ (P.energy t) z.1 =
      fderiv ℝ (massive F t) z.1 - innerSL ℝ (P.tilt t) :=
    (((P.smooth t pt).1.differentiable (by norm_num) z.1).hasFDerivAt.sub
      (innerSL ℝ (P.tilt t)).hasFDerivAt).fderiv
  change fderiv ℝ (P.energy t) z.1 (A x) - fderiv ℝ V.K z.2 (V.A x) -
    -(innerSL ℝ (P.tilt t) (A x)) = _
  rw [eq,sub_apply]
  ring

lemma common_read (D : Finset Lattice) (f : Lattice → Fin N)
    (P : Law d (N*2)) (Q : Law e (N*2)) (r m : ℝ) (ζ : Lattice → ℝ) (z : Sample d e) :
    (fun i => W P Q (testAxis D r m ζ f i) z) =
      components D (testPatch D r m ζ (field f (gap P Q z))) := by
  funext i
  rw [← gap_eval,read_axis]
  rfl

lemma transfer_match {n : ℕ} {a m b s E P Q : ℝ} {ζ u g g' : Fin n → ℝ}
    (h : Match a m b s E P Q ζ u g)
    (e : ∑ i, ζ i^2*(u i*g' i) = ∑ i, ζ i^2*(u i*g i)) :
    Nonempty (Match a m b s E P Q ζ u g') :=
  ⟨⟨h.form,h.work,h.H,h.R,by rw [e]; exact h.drift,
    h.coercive,h.nonneg,h.cutoff,h.moment,h.tail⟩⟩

end Orient.Vib.Block
