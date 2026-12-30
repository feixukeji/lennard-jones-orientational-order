import Orient.Swap.Str.White

/-! Aggregate the rectangle estimates without charging edges across
the cuts twice. The full metric still contains those edges. -/
noncomputable section
open LJ LJ.Local Orient.Concrete Set MeasureTheory Filter
open scoped Classical
namespace Orient.Swap.Str

variable {V U : Finset Lattice} {h M : ℝ}

def Partition (V : Finset Lattice) (h : ℝ) (B : Finset (Finset Lattice)) :=
  B.biUnion id = V ∧ (B : Set (Finset Lattice)).PairwiseDisjoint id ∧
    ∀ D ∈ B, ∃ I J, D = I ×ˢ J ∧ Block h I ∧ Block h J

variable {B : Finset (Finset Lattice)}

lemma Partition.sub (b : Partition V h B) {D} (d : D ∈ B) : D ⊆ V := by
  rw [← b.1]
  exact fun _ hx => Finset.mem_biUnion.mpr ⟨_,d,hx⟩

lemma Partition.sum (b : Partition V h B) (f : Lattice → ℝ) :
    ∑ D ∈ B, ∑ v ∈ D, f v = ∑ v ∈ V, f v := by
  rw [← b.1,Finset.sum_biUnion b.2.1]
  rfl

lemma edges_mono (s : V ⊆ U) : edges V ⊆ edges U := by
  intro e he
  simp only [edges,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true] at he ⊢
  exact ⟨s he.1,s he.2⟩

lemma gradient_mono (s : V ⊆ U) (z : Patch) : gradient V z ≤ gradient U z :=
  Finset.sum_le_sum_of_subset_of_nonneg (edges_mono s) fun _ _ _ => sq_nonneg _

lemma Partition.gradient (b : Partition V h B) (z : Patch) :
    ∑ D ∈ B, Str.gradient D z ≤ Str.gradient V z := by
  have g : (B : Set (Finset Lattice)).PairwiseDisjoint edges := by
    intro D hd E he ne
    apply Finset.disjoint_left.mpr
    intro e a c
    have x : e.1 ∈ D := (Finset.mem_product.mp (Finset.mem_filter.mp a).1).1
    have y : e.1 ∈ E := (Finset.mem_product.mp (Finset.mem_filter.mp c).1).1
    exact Finset.disjoint_left.mp (b.2.1 hd he ne) x y
  unfold Str.gradient
  rw [← Finset.sum_biUnion g]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro e he
  obtain ⟨D,d,m⟩ := Finset.mem_biUnion.mp he
  exact edges_mono (b.sub d) m

def averages (B : Finset (Finset Lattice)) (z : Patch) :=
  100 * ∑ D ∈ B, D.card*‖mean D z‖^2

lemma avg_meas (B : Finset (Finset Lattice)) : Measurable (averages B) := by
  unfold averages mean
  fun_prop

lemma avg_int (b : Partition V h B) {P : Measure Patch} [IsProbabilityMeasure P]
    (hp : BoundedOn P V M) : Integrable (averages B) P := by
  refine (integrable_const (100*(V.card*M^2))).mono' (avg_meas B).aestronglyMeasurable ?_
  filter_upwards [hp] with z hz
  unfold averages
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun D _ => mean_square D z).trans ?_)
    (by norm_num)
  unfold mass₂
  rw [b.sum,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hz i hi) 2

lemma box_estimate {I J : Finset ℤ} (a : Block h I) (b : Block h J) (x y : Patch) :
    let D := I ×ˢ J
    mass₂ D (x-y) ≤ 32*h^2*gradient D (x-y) +
      4*D.card*‖mean D x‖^2 + 4*D.card*‖mean D y‖^2 := by
  intro D
  have e : mean D (x-y) = mean D x - mean D y := by
    simp only [mean,Pi.sub_apply,Finset.sum_sub_distrib,smul_sub]
  have d := poincare a.connected b.connected (x-y)
  have g : 4*((I.card:ℝ)^2+J.card^2) ≤ 32*h^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) a.upper 2,
      pow_le_pow_left₀ (Nat.cast_nonneg _) b.upper 2]
  have t := tri_sq (mean D x) 0 (mean D y)
  rw [sub_zero,zero_sub,norm_neg,← e] at t
  linarith only [d,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) D.card),
    mul_le_mul_of_nonneg_right g (show 0 ≤ gradient D (x-y) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma strip_estimate (hh : 0 < h) (b : Partition V h B) (s : V ⊆ U)
    (p : Profile V h) (x y : Patch) :
    metric p (x-y) ≤ 802*h^2*diff U (x,y) + averages B x + averages B y := by
  have t (D) (d : D ∈ B) : mass₂ D (x-y) ≤ 32*h^2*gradient D (x-y) +
      4*(D.card*‖mean D x‖^2) + 4*(D.card*‖mean D y‖^2) := by
    obtain ⟨I,J,rfl,a,c⟩ := b.2.2 _ d
    simpa only [mul_assoc] using box_estimate a c x y
  have k := Finset.sum_le_sum t
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at k
  rw [show (∑ D ∈ B, mass₂ D (x-y)) = mass₂ V (x-y) from b.sum _] at k
  change _ ≤ 802*h^2*gradient U (x-y) + _ + _
  unfold averages
  linarith only [metric_bound hh p (x-y),k,
    mul_le_mul_of_nonneg_left (b.gradient (x-y)) (sq_nonneg h),
    mul_le_mul_of_nonneg_left (gradient_mono s (x-y)) (sq_nonneg h)]

def Profile.onSubset (p : Profile V h) (s : U ⊆ V) : Profile U h :=
  ⟨p.σ,p.χ,fun _ m => p.unit _ (s m),fun _ m => p.pos _ (s m),
    fun _ m => p.slow _ (edges_mono s m),fun _ m => p.lip _ (edges_mono s m)⟩

theorem strip_wall (hh : 0 < h) (b : Partition V h B)
    (p : Profile V h) (W : Lattice → ℝ) (z : Patch) {A : ℝ} (ha : 0 ≤ A)
    (moment : 16*(∑ v ∈ V, W v^4) ≤ h^2*A^4) :
    ∑ v ∈ V, W v*p.χ v*‖z v‖^2 ≤ A*metric p z := by
  have k (D) (d : D ∈ B) : ∑ v ∈ D, W v*p.χ v*‖z v‖^2 ≤
      A*(mass₂ D z + h^2*gradient D (scale p.χ z)) := by
    obtain ⟨I,J,rfl,a,c⟩ := b.2.2 _ d
    exact metric_wall hh a c (p.onSubset (b.sub d)) W z ha
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (b.sub d) (fun _ _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 16)).trans moment)
  have u := Finset.sum_le_sum k
  simp only [mass₂,← Finset.mul_sum,Finset.sum_add_distrib,b.sum] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (b.gradient _) (sq_nonneg h))) ha)

def White.slice {p : Profile V h} (w : White p) (hh : 0 < h) (b : Partition V h B)
    (s : V ⊆ U) (L : Laws U M) {H K : ℝ}
    (src : HasEntropy (L.source.map w.project) H) (ideal : HasEntropy (L.ideal.map w.project) K) :
    Slice L := by
  have := L.ps
  have := L.pi
  refine ⟨w.dim,w.project,w.measurable,H,K,src,ideal,w.multiplier,w.strict hh,802*h^2,
    by positivity,averages B,avg_meas _,avg_int (M := M) b ?_,avg_int (M := M) b ?_,?_⟩
  · exact L.bs.mono fun _ hx i hi => hx i (s hi)
  · exact L.bi.mono fun _ hx i hi => hx i (s hi)
  intro x y
  rw [w.cost]
  exact strip_estimate hh b s p x y

end Orient.Swap.Str
