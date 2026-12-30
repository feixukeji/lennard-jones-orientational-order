import SunHu.DefCrystal

/-! Euclidean area of a periodic set in units of a triangular cell and
a bound for the area within fixed distance of any prescribed bad atoms. -/
open LJ LJ.Low MeasureTheory Metric Real Finset
open scoped ENNReal Classical Pointwise
noncomputable section
namespace SunHu.Defect.Kernel

variable {M : ℝ}

/-- The reverse inclusion in the cell-area calculation in LJLow.CrBoxArea. -/
theorem volume_exact (p : 0 < M) : volume (cell0 M) = ENNReal.ofReal (unitArea*M^2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![M, M/2; 0, √3 / 2 * M]
  let I : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ico (-1/2 : ℝ) (1/2)
  have sub : (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (Matrix.toLin' A '' I) ⊆ cell0 M := by
    rintro x ⟨y,hy,h⟩
    have a := congrFun h 0
    have b := congrFun h 1
    simp [A, Matrix.toLin'_apply, Matrix.mulVec,dotProduct,Fin.sum_univ_two] at a b
    have c : c2 M x = y 1 := by
      rw [c2,←b]
      field_simp
    have d : c1 M x = y 0 := by
      rw [c1,c,←a]
      field_simp
      ring
    rw [cell0,Set.mem_ofPred_eq,d,c]
    exact ⟨hy 0 (Set.mem_univ _),hy 1 (Set.mem_univ _)⟩
  refine le_antisymm (LJ.Low.Index.cell_area p) ?_
  have t := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
    (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) (Matrix.toLin' A '' I)
  apply le_trans _ (measure_mono sub)
  apply le_trans _ t.ge
  have det : A.det = √3/2 * M^2 := by unfold A; rw [Matrix.det_fin_two_of];ring
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',det,abs_of_pos (by positivity)]
  unfold I unitArea
  rw [Real.volume_pi_Ico]
  norm_num

theorem total_area (p : 0 < M) : (area M).real Set.univ = M^2 := by
  rw [measureReal_def,area,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    volume_exact p,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr unit_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg unit_pos.le (sq_nonneg _)),
    inv_mul_cancel_left₀ unit_pos.ne']

def around (M : ℝ) (x : Plane) (R : ℝ) :=
  ⋃ d : Index, closedBall (x+triHom M d) R

theorem around_area (p : 0 < M) (x : Plane) {R : ℝ} (h : 0 ≤ R) :
    (area M).real (around M x R) ≤ unitArea⁻¹*(R^2*π) := by
  let := Countable.of_equiv Index (site p)
  have e := (fundamental p).measure_eq_tsum (closedBall x R)
  rw [←(site p).tsum_eq] at e
  have id (i : Index) :
      site p i +ᵥ closedBall x R = closedBall (x+triHom M i) R := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change triHom M i + z ∈ closedBall (x+triHom M i) R
      rw [add_comm,mem_closedBall,dist_add_left]
      exact hz
    · intro hx
      refine ⟨y-triHom M i,?_,?_⟩
      · rw [mem_closedBall,←dist_add_right _ _ (triHom M i),sub_add_cancel]
        exact hx
      · change triHom M i+(y-triHom M i)=y
        abel
  simp_rw [id] at e
  have a : volume.restrict (cell0 M) (around M x R) ≤ volume (closedBall x R) := by
    rw [around,e]
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro i
    rw [Measure.restrict_apply measurableSet_closedBall]
  rw [measureReal_def,area,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr unit_pos.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr unit_pos.le)
  exact (ENNReal.toReal_mono measure_closedBall_lt_top.ne a).trans
    (closed_area x h).le


variable {p : Powers} {ι : Type}
  {x : ι → Plane} {R r D : ℝ}

def farSet (M R : ℝ) (x : ι → Plane) :=
  {z : Plane | ∀ i : ι × Index, R ≤ dist (lift M x i) z}

theorem far_closed (M R : ℝ) (x : ι → Plane) : IsClosed (farSet M R x) := by
  rw [farSet,Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_le continuous_const
    (continuous_const.dist continuous_id'))

def nearFee (D : ℝ) := unitArea⁻¹*(D^2*π)

/-- The local chart implication applied on the chosen period.
Whenever an uncovered point is near a lifted atom, some failed star
must be within a uniformly bounded distance. -/
def CoversNear (M R D : ℝ) (x : ι → Plane) (failed : Finset ι) (tiles : Set Plane) :=
  ∀ z ∈ cell0 M, z ∉ tiles → ∀ i : ι × Index, dist (lift M x i) z < R →
    ∃ a ∈ failed, ∃ d : Index, dist z (lift M x (a,d)) ≤ D

theorem uncovered (mp : 0 < M) (dp : 0 ≤ D) {tiles : Set Plane} (tm : MeasurableSet tiles)
    {failed : Finset ι} (h : CoversNear M R D x failed tiles) :
    M^2 - (area M).real tiles ≤
      (area M).real (farSet M R x) + nearFee D*failed.card := by
  let := area_finite mp
  let U := ⋃ i ∈ failed, around M (x i) D
  have u : (area M).real U ≤ nearFee D * failed.card := by
    apply (measureReal_biUnion_finset_le failed (fun i => around M (x i) D)).trans
    apply (sum_le_sum (s:=failed) (fun i _ => around_area mp (x i) dp)).trans
    rw [sum_const,nsmul_eq_mul,nearFee,mul_comm]
  have v : tilesᶜ ∩ cell0 M ⊆ farSet M R x ∪ U := by
    rintro z ⟨zt,zc⟩
    by_cases a : z ∈ farSet M R x
    · exact Or.inl a
    · change ¬∀ i, R ≤ dist (lift M x i) z at a
      push Not at a
      obtain ⟨i,t⟩ := a
      obtain ⟨y,e,d,k⟩ := h _ zc zt i t
      exact Or.inr (Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨e,
        Set.mem_iUnion.mpr ⟨d,mem_closedBall.mpr k⟩⟩⟩)
  have eq : (area M).real (tilesᶜ ∩ cell0 M) = (area M).real tilesᶜ := by
    rw [measureReal_def,measureReal_def,area,Measure.smul_apply,Measure.smul_apply,
      Measure.restrict_apply (tm.compl.inter (measurableSet_cell0 M)),
      Measure.restrict_apply tm.compl,Set.inter_assoc,Set.inter_self]
  rw [←total_area mp,←measureReal_compl tm,←eq]
  exact ((measureReal_mono v).trans (measureReal_union_le _ _)).trans (add_le_add_right u _)

theorem Minor.far_cell_bound [Fintype ι] (m : Minor p) (mp : 0 < M) (rp : 0 < r)
    (sm : r ≤ 1) (hr : 1 ≤ R) (large : 50*m.C/(r^2*R^2) ≤ p.k₀/2)
    (s : Separated (lift M x) r) :
    p.k₀^2/(4*m.rowPrice)*(area M).real (farSet M R x) ≤
      discrepancy (m.K M) x p.k₀ (M^2) := by
  apply m.deficit mp (far_closed _ _ _).measurableSet
  intro y hy
  obtain ⟨a,b⟩ := m.far s rp sm hr y hy
  apply le_trans _ ((le_abs_self _).trans (b.trans large))
  apply le_of_eq
  rw [a.tsum_prod,tsum_fintype,field]
  apply sum_congr rfl
  intro i _
  rw [one_mul,K,periodized]
  apply tsum_congr
  intro d
  dsimp only [lift]
  congr 1
  abel

end SunHu.Defect.Kernel
