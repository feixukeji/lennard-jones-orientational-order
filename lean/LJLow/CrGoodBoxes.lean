import LJLow.CrSquares

/-! # Proposition 11.3. The good-square test on labelled configurations -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair Classical
variable {m n ℓ M ρ : ℝ} {N : ℕ}

noncomputable def blockPairs (P : SPair m n ℓ) (q : Plane) (M : ℝ) (x : Mob N) :=
  ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
    if x p.1 ∈ Sq q M ∧ x p.2 ∈ Sq q M then P.w (x p.1 - x p.2) else 0

noncomputable def blockSignal (G : Ker) (q : Plane) (M : ℝ) (x : Mob N) (z : Plane) :=
  ∑ i, if x i ∈ Sq q M then G.F (z - x i) else 0

noncomputable def blockEnergy (P : SPair m n ℓ) (G : Ker) (q : Plane) (M ρ : ℝ) (x : Mob N) :=
  1/2 * blockPairs P q M x + 1/2 * ∫ z in Sqi q M ρ, blockSignal G q M x z ^ 2

noncomputable def good (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (M ρ E : ℝ) (x : Mob N) :=
  Q.filter fun q => blockEnergy P G q M ρ x ≤ 2 * E

lemma w_meas (P : SPair m n ℓ) : Measurable P.w := by
  have h := P.K.continuous_F.measurable
  unfold SPair.w Gen.V
  fun_prop

lemma block_meas (P : SPair m n ℓ) (G : Ker) (q : Plane) (M ρ : ℝ) :
    Measurable (blockEnergy P G q M ρ (N := N)) := by
  have h1 : Measurable (blockPairs P q M (N := N)) := by
    refine Finset.measurable_fun_sum _ fun p _ => Measurable.ite
      (((show Measurable (fun x : Mob N => x p.1) from measurable_pi_apply _) (measurableSet_Sq q M)).inter
       ((show Measurable (fun x : Mob N => x p.2) from measurable_pi_apply _) (measurableSet_Sq q M))) ?_ measurable_const
    exact (w_meas P).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have h2 : Measurable (fun t : Mob N × Plane => blockSignal G q M t.1 t.2 ^ 2) := by
    refine Measurable.pow_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
    have h : Measurable (fun t : Mob N × Plane => t.1 i) := (measurable_pi_apply _).comp measurable_fst
    exact Measurable.ite (h (measurableSet_Sq _ _))
      (G.continuous_F.measurable.comp (measurable_snd.sub h)) measurable_const
  exact (h1.const_mul _).add ((h2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Sqi q M ρ))).measurable.const_mul _)

lemma block_pair_bound (P : SPair m n ℓ) (G : Ker) {q : Plane} (ρ : ℝ)
    {x : Mob N} (hi : Function.Injective x) {i j : Fin N} (hne : i ≠ j)
    (hi' : x i ∈ Sq q M) (hj : x j ∈ Sq q M) :
    P.w (x i - x j) ≤ 2 * blockEnergy P G q M ρ x := by
  have h1 : P.w (x i - x j) ≤ blockPairs P q M x := by
    unfold blockPairs
    refine le_trans ?_ (Finset.single_le_sum (a := (i,j)) (fun p hp => ?_) (by simp [hne]))
    · simp [hi',hj]
    · split
      · exact P.w_nonneg (sub_ne_zero.mpr (hi.ne (Finset.mem_offDiag.mp hp).2.2))
      · exact le_rfl
  have h2 : 0 ≤ ∫ z in Sqi q M ρ, blockSignal G q M x z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold blockEnergy
  linarith

theorem good_separation (P : SPair m n ℓ) (hl : 0 < ℓ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (G : Ker) (Q : Finset Plane) (M ρ E : ℝ), ℓ ≤ ρ → E ≤ e →
    ∀ N (x : Mob N), Function.Injective x →
    ∀ i, x i ∈ interiors (good P G Q M ρ E x) M (19 * ρ) →
      ∀ j, i ≠ j → 8/10 * ℓ ≤ ‖x i - x j‖ := by
  obtain ⟨w,hw,h⟩ := P.low
  refine ⟨w/8,by positivity,?_⟩
  intro G Q M ρ E hρ he N x hi i hmem j hne
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp hmem
  have hq' := (Finset.mem_filter.mp hq).2
  by_contra! hd
  have hj : x j ∈ Sq q M := by_contra fun hn => by linarith [dist_Sqi hx hn]
  have h1 := block_pair_bound P G ρ hi hne (Sqi_subset (by linarith) hx) hj
  have h2 : w ≤ P.w (x i - x j) := h _ (sub_ne_zero.mpr (hi.ne hne)) (by linarith)
  linarith

end LJ.Low.Index
