import Order.ConvexExtension
import Orient.Vib.Gra.Center

/-! The centred input may be expressed in any orthonormal frame at
each site. The affine term of the Taylor expansion then has zero mean. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal RealInnerProductSpace
namespace Orient.Vib.Pinned

variable {b : Record} {Q : Measure b.Space} {H β : ℝ}
  {L : List (b.Space → ℝ≥0∞)} {A : Frames b}

def axesBack (A : Frames b) : InputVec b →L[ℝ] b.Space :=
  (rotateSites b (fun i => (A i).symm)).comp (flatten b).symm.toContinuousLinearMap

lemma axes_input (A : Frames b) (β : ℝ) (Q : Measure b.Space) (x : b.Space) :
    axesBack A (toInput b A β Q x) = √β • (x-∫ y, y ∂Q) := by
  change rotateSites b (fun i => (A i).symm) ((flatten b).symm (flatten b _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext1 i
  change (A i).symm (√β • A i _) = √β • _
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply]
  rfl

abbrev WallList (b : Record) (L : List (b.Space → ℝ≥0∞)) (A : Frames b) (β : ℝ)
    (Q : Measure b.Space) :=
  (i : Fin L.length) → ActualWall b A β Q (L.get i)

def paid (b : Record) (L : List (b.Space → ℝ≥0∞)) (skip : Finset (Fin L.length))
    (x : b.Space) := ∑ i ∈ skipᶜ, L.get i x

def billAt (W : WallList b L A β Q) (skip : Finset (Fin L.length)) (n : ℕ)
    (i : Fin L.length) (x : InputVec b) :=
  if i ∈ skip then 0 else
    Mod.penalty (FinVol.Radial.join n) ((W i).base+(W i).actual x)

def regularized (F : b.Space → ℝ) (W : WallList b L A β Q)
    (skip : Finset (Fin L.length)) (n : ℕ) (x : InputVec b) :=
  F (axesBack A x) + ∑ i, billAt W skip n i x

lemma input_preserves (A : Frames b) (β : ℝ) (Q : Measure b.Space) :
    MeasurePreserving (toInput b A β Q) Q (inputLaw b A β Q) :=
  ⟨toInput_meas ..,input_map ..⟩

lemma centered_variational {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
    (hk : SmoothEnergy K) (ent : HasEntropy P H) (mean : (∫ x, x ∂P) = 0)
    (z : Vec d) :
    H ≤ (∫ x, K x ∂P) + log (integralZ (shifted K z)) := by
  have h := shifted_smooth hk z
  have := ent.1
  have := (probability_gibbs h).1
  have a := variational h (P := probability _) (integralZ_pos h) rfl ent
  have hi : Integrable (fun x => x) P := ent.2.1.integrable (by norm_num)
  let f := innerSL ℝ z
  have e : shifted K z = fun x => K x - f x := by
    funext x; rw [shifted,show f x = _ from innerSL_apply_apply ..]
  rw [show (∫ x, shifted K z x ∂P) = ∫ x, K x ∂P by
    rw [e,integral_sub (integrable_energy hk ent.2.1) (f.integrable_comp hi),
      f.integral_comp_comm hi,mean,map_zero,sub_zero]] at a
  exact a

lemma paid_bound {f : b.Space → ℝ} {skip : Finset (Fin L.length)}
    (hi : Integrable f Q) (finite : (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤)
    (le : ∀ᵐ x ∂Q, ENNReal.ofReal (f x) ≤ paid b L skip x) :
    (∫ x, f x ∂Q) ≤ (∫⁻ x, paid b L skip x ∂Q).toReal := by
  have i : Integrable (fun x => max (f x) 0) Q := hi.sup (integrable_zero _ _ _)
  refine (integral_mono hi i (fun _ => le_max_left _ _)).trans ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal finite,
    ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => le_max_right _ _)]
  exact lintegral_mono_ae (le.mono fun _ h => by simpa using h)

end Orient.Vib.Pinned
