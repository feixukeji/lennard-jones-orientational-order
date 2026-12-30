import Order.FaceMultiplicity
import Orient.Rec.Period

noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Faces

private lemma mass_with_void (p : Period) {ι : Type} (I : Finset ι) (T : ι → Set Plane)
    (mt : ∀ t, MeasurableSet (T t)) {D : Set Plane} (md : MeasurableSet D) (sub : D ⊆ p.domain)
    (avoid : ∀ t ∈ I, ∀ x ∈ T t, p.fold x ∉ D)
    (multi : ∀ z : Plane, ∀ S : Finset (ι × Lattice),
      (∀ j ∈ S, j.1 ∈ I ∧ z-p.shift j.2 ∈ T j.1) → S.card ≤ 6) :
    (∑ t ∈ I, volume.real (T t)) + 6*volume.real D ≤ 6*p.area := by
  let J := I.disjSum (univ : Finset (Fin 6))
  let U : ι ⊕ Fin 6 → Set Plane := Sum.elim T (fun _ => D)
  have mu : ∀ t, MeasurableSet (U t) := by
    rintro (t | k)
    · exact mt t
    exact md
  have total : ∑ t ∈ J, volume.real (U t) ≤ 6*p.area := by
    refine triangle_mass p J U mu fun z S hit => ?_
    by_cases hz : p.fold z ∈ D
    · have inc : S ⊆ univ.image (fun k : Fin 6 => ((Sum.inr k : ι ⊕ Fin 6), p.index z)) := by
        rintro ⟨t | k, v⟩ hj
        · have off := avoid t (inl_mem_disjSum.mp (hit _ hj).1) (z-p.shift v) (hit _ hj).2
          rw [sub_eq_add_neg, ← p.shift_neg, p.fold_add] at off
          exact (off hz).elim
        have mem : z-p.shift v ∈ D := (hit _ hj).2
        have eq := (p.mem_domain_iff z v).mp (sub mem)
        exact mem_image.mpr ⟨k, mem_univ _, Prod.ext rfl eq.symm⟩
      exact (card_le_card inc).trans (card_image_le.trans (by simp))
    let A := (I ×ˢ S.image Prod.snd).filter fun j => z-p.shift j.2 ∈ T j.1
    have inc : S ⊆ A.image (fun j => ((Sum.inl j.1 : ι ⊕ Fin 6), j.2)) := by
      rintro ⟨t | k, v⟩ hj
      · exact mem_image.mpr ⟨(t,v), mem_filter.mpr ⟨mem_product.mpr
          ⟨inl_mem_disjSum.mp (hit _ hj).1, mem_image_of_mem Prod.snd hj⟩, (hit _ hj).2⟩, rfl⟩
      have mem : z-p.shift v ∈ D := (hit _ hj).2
      rw [(p.mem_domain_iff z v).mp (sub mem)] at mem
      exact (hz mem).elim
    refine (card_le_card inc).trans (card_image_le.trans (multi z A ?_))
    intro j hj
    exact ⟨(mem_product.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  simpa only [J, U, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using total

theorem void_area {l q η M : ℝ} {p : Period} {Y : Cloud}
    (hl : 0 < l) (hq : q ≤ 1/100) (he : 0 ≤ η)
    (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain)
    (hp : p.L = M*l) {D : Set Plane} (meas : MeasurableSet D) (sub : D ⊆ p.domain)
    (clear : ∀ z ∈ D, ∀ a ∈ Y, 2*l ≤ sepDist p z a.1) :
    volume.real D ≤ (Real.sqrt 3/2)*l^2*(M^2-covered p l q Y ∅) := by
  obtain ⟨R, hR⟩ := (Y.finite_toSet.image (fun i => ‖i.1‖ + 13/10*l)).bddAbove
  have hr : ∀ i ∈ Y, ‖i.1‖ + 13/10*l ≤ R := fun i hi => hR (Set.mem_image_of_mem _ hi)
  let I := list l q (p.lift (points Y)) Y R
  have avoid (t) (ht : t ∈ I) (x) (hx : x ∈ inside t) : p.fold x ∉ D := by
    intro hit
    obtain ⟨base, _, _, _, left, right, _⟩ := (triple_mem hr t).mp ht
    obtain ⟨a, b, ha, hb, sum, eq⟩ := hx
    have far := (clear _ hit _ base).trans (p.sep_le _ _ (p.index x))
    rw [Period.fold, sub_right_comm, sub_add_cancel, eq] at far
    have bound := far.trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at bound
    linarith only [bound, mul_le_mul_of_nonneg_left left.2 ha.le,
      mul_le_mul_of_nonneg_left right.2 hb.le, mul_lt_mul_of_pos_right sum hl, hl]
  have bound := mass_with_void p I inside (fun t => (open_triangle ..).1) meas sub avoid
    fun z S mem => face_multiplicity hl hq he sep dom z S fun j hj =>
      ⟨((triple_mem hr _).mp (mem j hj).1).1, ((triple_mem hr _).mp (mem j hj).1).2, (mem j hj).2⟩
  have area (t : Triple) : volume.real (inside t) = weight t := by
    rw [measureReal_def, inside, (open_triangle ..).2, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have total : 6*(√3/2)*l^2*covered p l q Y ∅ = ∑ t ∈ I, weight t := by
    rw [covered_sum hr, mul_div_cancel₀ _ (by positivity)]
  simp_rw [area] at bound
  rw [← total, Period.area, hp] at bound
  linarith only [bound]

end Orient.Faces
