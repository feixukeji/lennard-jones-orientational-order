import Orient.Evo.Period

/-! Order properties of the positive operator in (8.2). All comparisons are
on the admissible sector; no bound on the correction elsewhere is used. -/
noncomputable section
open Set MeasureTheory LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo

lemma integrate_mono {k : ℕ} {B : Set Plane} {f g : Cloud → ℝ≥0∞}
    (h : ∀ X : Cloud, (∀ x ∈ X, ∀ i ∈ x.2, i < k) → f X ≤ g X) :
    integrate k B f ≤ integrate k B g := by
  apply ENNReal.tsum_le_tsum
  intro n
  refine mul_le_mul_of_nonneg_left
    (lintegral_mono fun x => Finset.sum_le_sum fun σ _ => h _ ?_) (by positivity)
  intro y hy i hi
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
  exact v.isLt

lemma integrate_const_mul (k : ℕ) (B : Set Plane) (f : Cloud → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    integrate k B (fun X => c * f X) = c * integrate k B f := by
  rw [integrate,integrate,← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [← Finset.mul_sum,lintegral_const_mul' c _ hc]
  rw [mul_left_comm]

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {z : Plane} {t : ℝ}

def Central (r : Run) (j : ℕ) (p : Period) :=
  ∀ ν, r.polygon j p ν ⊆ p.domain

lemma central (a : Params) (U : Correction) (j : ℕ) (p : Period) :
    Central (Concrete.run a U) j p := fun _ _ h => h.1

lemma support (hc : Central r j p) (hx : r.sectorOK j p X)
    {D : Cloud} {f : Lattice → Plane} {A : Cloud}
    (ha : ∀ x ∈ A, ∀ i ∈ x.2, i < r.a.topBit j + 1)
    (h : r.coeff j p z t (X \ D) D f A id ≠ 0) :
    r.sectorOK j p ((X \ D) ∪ A) := by
  have sub (x) (h : x ∈ X \ D) := (Finset.mem_sdiff.mp h).1
  have e := p.move_id (X := X \ D) fun x h => (hx.2 x (sub x h)).1
  simp only [Run.coeff,e] at h
  split at h
  case isFalse => contradiction
  rename_i hA
  refine ⟨?_,?_⟩
  · by_contra bad
    simp only [Run.gamma,bad,false_and,↓reduceIte,mul_zero,zero_mul,ne_eq,not_true_eq_false] at h
  intro x h
  rcases Finset.mem_union.mp h with g|g
  · exact hx.2 x (sub x g)
  · exact ⟨hc _ (hA x g),fun i hi => Nat.le_of_lt_succ (ha x g i hi)⟩

lemma incoming_le (hc : Central r j p) (hx : r.sectorOK j p X)
    {U V : Correction} {s : ℝ}
    (h : ∀ Y, r.sectorOK j p Y → V p Y - U p Y ≤ s) :
    r.incoming j p z t X [] V ≤ ENNReal.ofReal (Real.exp (s - (V p X - U p X))) *
      r.incoming j p z t X [] U := by
  unfold Run.incoming
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  rw [← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  apply integrate_mono
  intro A ha
  simp only [Run.partials]
  by_cases eq : r.coeff j p z t (X \ D) D f A id = 0
  · simp [eq]
  have w := h _ (support hc hx ha eq)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _))

lemma incoming_eq (hc : Central r j p) (hx : r.sectorOK j p X)
    {U V : Correction} (h : ∀ Y, r.sectorOK j p Y → V p Y = U p Y) :
    r.incoming j p z t X [] V = r.incoming j p z t X [] U := by
  have le {U V : Correction} (g : ∀ Y, r.sectorOK j p Y → V p Y = U p Y) :
      r.incoming j p z t X [] V ≤ r.incoming j p z t X [] U := by
    simpa only [g X hx,sub_self,Real.exp_zero,ENNReal.ofReal_one,one_mul] using
      (incoming_le (z := z) (t := t) hc hx (V := V) (U := U)
        (s := 0) (fun Y hy => sub_nonpos.mpr (g Y hy).le))
  exact le_antisymm (le h) (le fun Y hy => (h Y hy).symm)

def rate (r : Run) (j : ℕ) (p : Period) (X : Cloud) (t : ℝ) (V : Correction) : ℝ :=
  (∫ z in p.domain, (r.incoming j p z t X [] V).toReal) / (r.a.R j : ℝ)^2

lemma rate_nonneg (V : Correction) : 0 ≤ rate r j p X t V :=
  div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) (sq_nonneg _)

def intensity (r : Run) (j : ℕ) (p : Period) := r.a.δ j * p.area / (r.a.R j : ℝ)^2

lemma intensity_nonneg (cold : r.a.Cold) : 0 ≤ intensity r j p := by
  have := cold.2.1
  have := cold.1
  have := p.area_pos
  unfold intensity Params.δ Params.polynomial
  positivity

lemma incoming_bound (hc : Central r j p) (hi : r.Inflow j) (hp : r.a.radius j ≤ p.L)
    (hx : r.sectorOK j p X) (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ p.domain)
    {V : Correction} {s : ℝ} (h : ∀ Y, r.sectorOK j p Y → V p Y - r.U j p Y ≤ s) :
    r.incoming j p z t X [] V ≤
      ENNReal.ofReal (Real.exp (s - (V p X - r.U j p X)) * r.a.δ j) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (incoming_le hc hx h).trans (mul_le_mul_of_nonneg_left
    (hi p hp z hz t ht X hx [] (by simp) (by simp)) (by positivity))

lemma rate_bound (cold : r.a.Cold) (hc : Central r j p) (hi : r.Inflow j)
    (hp : r.a.radius j ≤ p.L) (hx : r.sectorOK j p X) (ht : t ∈ Icc (0:ℝ) 1)
    {V : Correction} {s : ℝ} (h : ∀ Y, r.sectorOK j p Y → V p Y - r.U j p Y ≤ s) :
    rate r j p X t V ≤ Real.exp (s - (V p X - r.U j p X)) * intensity r j p := by
  have hd : 0 ≤ r.a.δ j := by
    have := cold.1
    have := cold.2.1
    unfold Params.δ Params.polynomial
    positivity
  rw [rate,intensity,← mul_div_assoc,← mul_assoc,← p.domain_real]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const p.domain_lt_top
  intro z hz
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (incoming_bound hc hi hp hx ht hz h)

end Orient.Evo
