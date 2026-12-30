import Orient.Vib.Whiten

/-! Actual walls of `D.book` as affine maps of the whitened displacements.
The equality here holds on the entire lifted coordinate space, including
arguments at which the singular wall cost is infinite. -/
noncomputable section
open LJ MeasureTheory Finset Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Vib

abbrev InputVec (b : Record) := Vec (b.free*2)

def toInput (b : Record) (A : Frames b) (β : ℝ) (Q : Measure b.Space) :=
  (flatten b) ∘ centered b A β (∫ x, x ∂Q)

lemma input_map {b : Record} (A : Frames b) (β : ℝ) (Q : Measure b.Space) :
    Q.map (toInput b A β Q) = inputLaw b A β Q :=
  (Measure.map_map (flatten b).continuous.measurable (centered_meas _ _ _ _)).symm

lemma toInput_meas {b : Record} (A : Frames b) (β : ℝ) (Q : Measure b.Space) :
    Measurable (toInput b A β Q) :=
  (flatten b).continuous.measurable.comp (centered_meas _ _ _ _)

private lemma cell_pair (X Y : Patch) (a b : ℝ) (i : Lattice) :
    cell (a • X + b • Y) i = a • cell X i + b • cell Y i := by
  apply Prod.ext <;>
    simp only [cell,columns,Pi.add_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_add,Prod.snd_add] <;> module

private lemma grad_pair (X Y : Patch) (a b : ℝ) (s : ℕ) (i : Lattice) :
    grad (a • X + b • Y) s i = a • grad X s i + b • grad Y s i := by
  simp only [grad,cell_pair,sum_add_distrib,← Finset.smul_sum]
  module

lemma test_pair {s : ℕ} {w : Patch → Plane × Plane} (hw : w ∈ tests s)
    (X Y : Patch) (a b : ℝ) : w (a • X + b • Y) = a • w X + b • w Y := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hw
  obtain ⟨k,_,c,_,h⟩ := hw
  rcases h with ⟨i,_,rfl⟩|h
  · dsimp only
    rw [show (a • X + b • Y) ∘ turn k c = a • (X ∘ turn k c) + b • (Y ∘ turn k c) from rfl,
      grad_pair,grad_pair]
    module
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      apply Prod.ext <;>
        simp only [columns,Function.comp_apply,Pi.add_apply,Pi.smul_apply,
          Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add] <;>
        module
    contradiction

def testMap {s : ℕ} {w : Patch → Plane × Plane} (hw : w ∈ tests s) :
    Patch →ₗ[ℝ] Plane × Plane where
  toFun := w
  map_add' X Y := by simpa using test_pair hw X Y 1 1
  map_smul' a X := by simpa using test_pair hw X X a 0

def fourCoords : Plane × Plane →ₗ[ℝ] Vec 4 where
  toFun F := !₂[F.1 0,F.1 1,F.2 0,F.2 1]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' a X := by ext i; fin_cases i <;> rfl

lemma fourCoords_norm (F : Plane × Plane) : ‖fourCoords F‖ = frob F := by
  rw [frob,EuclideanSpace.norm_eq,EuclideanSpace.norm_sq_eq F.1,EuclideanSpace.norm_sq_eq F.2]
  simp [fourCoords,Fin.sum_univ_succ]
  ring_nf

variable {b : Record} {p : Period} {a : Params} {U : Correction}

def movedPart (p : Period) (b : Record) (Y : Patch) : b.Space →ₗ[ℝ] Patch where
  toFun x z := if h : ∃ i, p.wrap (b.lift i) = p.wrap (Y z) then x h.choose else 0
  map_add' x y := by funext z; simp only [Pi.add_apply]; split <;> simp
  map_smul' r x := by funext z; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

lemma moved_affine (p : Period) (b : Record) (x y : b.Space) (Y : Patch) :
    Code.moved p b x ∘ Y = Code.moved p b y ∘ Y + movedPart p b Y (x-y) := by
  funext z
  simp only [Code.moved,Function.comp_apply,Pi.add_apply,movedPart,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.sub_apply]
  split <;> abel

def physicalDisplacement (A : Frames b) (β : ℝ) : InputVec b →ₗ[ℝ] b.Space :=
  (Real.sqrt β)⁻¹ • ((rotateSites b (fun i => (A i).symm)).toLinearMap.comp
    (flatten b).symm.toLinearEquiv.toLinearMap)

lemma displacement_input (A : Frames b) {β : ℝ} (hβ : 0 < β) (Q : Measure b.Space)
    (x : b.Space) :
    physicalDisplacement A β (toInput b A β Q x) = x - ∫ y, y ∂Q := by
  let y := ∫ y, y ∂Q
  change (Real.sqrt β)⁻¹ • rotateSites b (fun i => (A i).symm)
    ((flatten b).symm (flatten b (centered b A β y x))) = x-y
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext1 i
  change (Real.sqrt β)⁻¹ • (A i).symm (Real.sqrt β • A i (x i-y i)) = x i-y i
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply,inv_smul_smul₀ (Real.sqrt_pos.mpr hβ).ne']

structure ActualWall (b : Record) (A : Frames b) (β : ℝ) (Q : Measure b.Space)
    (w : b.Space → ℝ≥0∞) where
  base : Vec 4
  actual : InputVec b →L[ℝ] Vec 4
  eq : ∀ x, w x = wall ‖base+actual (toInput b A β Q x)‖

lemma actual_test (A : Frames b) (Q : Measure b.Space) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ c) (Y : Patch) {s : ℕ} {w : Patch → Plane × Plane}
    (h : w ∈ tests s) :
    Nonempty (ActualWall b A β Q (fun x => wall (c*frob (w (Code.moved p b x ∘ Y))))) := by
  let F := c • fourCoords.comp (testMap h)
  let T := (F.comp (movedPart p b Y)).comp (physicalDisplacement A β)
  let y := ∫ y, y ∂Q
  refine ⟨⟨F (Code.moved p b y ∘ Y),T.toContinuousLinearMap,fun x => ?_⟩⟩
  change wall (c*frob (w (Code.moved p b x ∘ Y))) =
    wall ‖F (Code.moved p b y ∘ Y) + F (movedPart p b Y
      (physicalDisplacement A β (toInput b A β Q x)))‖
  rw [displacement_input A hβ,← map_add,← moved_affine]
  change _ = wall ‖c • fourCoords (w (Code.moved p b x ∘ Y))‖
  rw [norm_smul,Real.norm_of_nonneg hc,fourCoords_norm]

theorem actual_walls {j : ℕ} (hb : 0 < a.b) (hβ : 0 < a.β)
    {y : b.Space} (A : Frames b) (Q : Measure b.Space) {w : b.Space → ℝ≥0∞}
    (h : w ∈ (D.book a U).walls (D.run a U) j p b y) :
    Nonempty (ActualWall b A a.β Q w) := by
  simp only [Book.walls,List.mem_flatMap] at h
  obtain ⟨i,_,k,_,h⟩ := h
  split at h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp only [D,Code.book] at hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_def]
    simp_rw [show ∀ x : ℝ, Real.sqrt (2^k)*x/a.b = (Real.sqrt (2^k)/a.b)*x from
      fun x => by ring]
    exact actual_test A Q hβ (by positivity) _ ht
  contradiction

end Orient.Vib
