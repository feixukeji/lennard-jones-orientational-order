import Orient.Swap.Str.Uniform
import Orient.Swap.Exchanges

/-! The quantity Aₗ in §7.5 is an infimum over genuine joint laws of
the restricted fields. Counting both orientations of an edge just fixes
the normalization of the convexity constant. -/
noncomputable section
open Set LJ.Local Orient.Concrete MeasureTheory Filter
open scoped Classical
namespace Orient.Swap.Str

def depth (R n : ℕ) := 3 * ∑ i ∈ Finset.Ico 1 (n+1), width R i

def region (R n : ℕ) := (supplied R true false).filter fun v =>
  3*R ≤ rad v + depth R n ∧ rad v < 4*R + depth R n

def edges (V : Finset Lattice) :=
  (V ×ˢ Finset.univ).filter fun e : Lattice × Fin 6 => e.1+eu e.2 ∈ V

def gradient (V : Finset Lattice) (z : Patch) : ℝ :=
  ∑ e ∈ edges V, ‖z (e.1+eu e.2)-z e.1‖^2

def cut (V : Finset Lattice) (z : Patch) : Patch :=
  fun i => if i ∈ V then z i else 0

def diff (V : Finset Lattice) (z : Patch × Patch) := gradient V (z.1-z.2)

variable {V W : Finset Lattice} {P Q J : Measure Patch} {R n : ℕ} {M : ℝ}

lemma cut_meas (V : Finset Lattice) : Measurable (cut V) := by
  apply Measurable.of_eval
  intro i
  by_cases e : i ∈ V
  · simpa only [cut,ite_eq_left e] using (measurable_pi_apply i : Measurable (fun u : Patch => u i))
  simpa only [cut,ite_eq_right e] using (measurable_const : Measurable (fun _ : Patch => (0:LJ.Plane)))

lemma diff_meas (V : Finset Lattice) : Measurable (diff V) := by
  unfold diff gradient
  simp only [Pi.sub_apply]
  fun_prop

lemma diff_nn (V : Finset Lattice) (z : Patch × Patch) : 0 ≤ diff V z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma restrict_diff (sub : V ⊆ W) (x y : Patch) :
    diff V (cut V x,cut V y) ≤ diff W (x,y) := by
  have h : edges V ⊆ edges W := by
    intro e he
    simp only [edges,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true] at he ⊢
    exact ⟨sub he.1,sub he.2⟩
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun e : Lattice × Fin 6 => ‖(x-y) (e.1+eu e.2)-(x-y) e.1‖^2) h
      fun _ _ _ => sq_nonneg _)
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨m,k⟩ := Finset.mem_filter.mp he
  simp only [Pi.sub_apply,cut,ite_eq_left k,ite_eq_left (Finset.mem_product.mp m).1]

lemma region_mono {m : ℕ} (h : n ≤ m) : region R n ⊆ region R m := by
  have d : depth R n ≤ depth R m := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
    (Finset.Ico_subset_Ico le_rfl (by omega)))
  intro v hv
  simp only [region,Finset.mem_filter] at hv ⊢
  exact ⟨hv.1,by omega,by omega⟩

lemma region_count (hr : 1 ≤ R) (n : ℕ) : (edges (region R n)).card ≤ 726*R^2 := by
  have sub : region R n ⊆ box (5*R) := by
    intro v hv
    have g := (annulus_mem.mp (Finset.mem_filter.mp hv).1).2
    rw [box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    unfold rad at g
    omega
  have e : (box (5*R)).card ≤ (11*R)^2 := by
    rw [box,Finset.card_product,Int.card_Icc,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans e)).trans_eq (by ring)

def BoundedOn (P : Measure Patch) (V : Finset Lattice) (M : ℝ) :=
  ∀ᵐ x ∂P, ∀ i ∈ V, ‖x i‖ ≤ M

structure Joint (P Q : Measure Patch) (J : Measure (Patch × Patch)) : Prop where
  left : J.map Prod.fst = P
  right : J.map Prod.snd = Q

def minCost (V : Finset Lattice) (P Q : Measure Patch) :=
  sInf {x | ∃ J, Joint P Q J ∧ x = ∫ z, diff V z ∂J}

lemma le_minCost {b : ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ J, Joint P Q J → b ≤ ∫ z, diff V z ∂J) : b ≤ minCost V P Q := by
  apply le_csInf
  · exact ⟨_,P.prod Q,⟨by simp,by simp⟩,rfl⟩
  rintro _ ⟨J,hj,rfl⟩
  exact h J hj

lemma minCost_le {J : Measure (Patch × Patch)} (h : Joint P Q J) :
    minCost V P Q ≤ ∫ z, diff V z ∂J :=
  csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; exact integral_nonneg (diff_nn _)⟩ ⟨J,h,rfl⟩

lemma Joint.prob [IsProbabilityMeasure P] {J : Measure (Patch × Patch)} (h : Joint P Q J) :
    IsProbabilityMeasure J :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (h.left ▸ ‹_›)

lemma Joint.fst {J : Measure (Patch × Patch)} (h : Joint P Q J) :
    MeasurePreserving Prod.fst J P := ⟨measurable_fst,h.left⟩

lemma Joint.snd {J : Measure (Patch × Patch)} (h : Joint P Q J) :
    MeasurePreserving Prod.snd J Q := ⟨measurable_snd,h.right⟩

lemma diff_bound {J : Measure (Patch × Patch)} (h : Joint P Q J)
    (hp : BoundedOn P V M) (hq : BoundedOn Q V M) :
    ∀ᵐ z ∂J, diff V z ≤ (edges V).card*(4*M)^2 := by
  filter_upwards [h.fst.quasiMeasurePreserving.ae hp,h.snd.quasiMeasurePreserving.ae hq]
    with z l r
  refine (Finset.sum_le_card_nsmul _ _ _ (fun e he => ?_)).trans_eq (nsmul_eq_mul _ _)
  obtain ⟨i,k⟩ := Finset.mem_filter.mp he
  have b (v) (hv : v ∈ V) : ‖(z.1-z.2) v‖ ≤ 2*M :=
    (norm_sub_le _ _).trans (by linarith [l v hv,r v hv])
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (by linarith [b _ k,b _ (Finset.mem_product.mp i).1])) 2

lemma diff_integrable [IsProbabilityMeasure P] {J : Measure (Patch × Patch)} (h : Joint P Q J)
    (hp : BoundedOn P V M) (hq : BoundedOn Q V M) : Integrable (diff V) J := by
  have := h.prob
  refine (integrable_const ((edges V).card*(4*M)^2)).mono' (diff_meas V).aestronglyMeasurable ?_
  filter_upwards [diff_bound h hp hq] with z hz
  rwa [Real.norm_eq_abs,abs_of_nonneg (diff_nn _ _)]

structure Laws (V : Finset Lattice) (M : ℝ) where
  source : Measure Patch
  ideal : Measure Patch
  ps : IsProbabilityMeasure source
  pi : IsProbabilityMeasure ideal
  bs : BoundedOn source V M
  bi : BoundedOn ideal V M

def Laws.cost (L : Laws V M) := minCost V L.source L.ideal

lemma Laws.cost_bound (L : Laws V M) : L.cost ∈ Icc 0 ((edges V).card*(4*M)^2) := by
  have := L.ps
  have := L.pi
  have h : Joint L.source L.ideal (L.source.prod L.ideal) := ⟨by simp,by simp⟩
  refine ⟨le_minCost fun _ _ => integral_nonneg (diff_nn _),(minCost_le h).trans ?_⟩
  simpa using integral_mono_ae (diff_integrable h L.bs L.bi) (integrable_const _)
    (diff_bound h L.bs L.bi)

def size (a : Params) (j : ℕ) := a.C*Real.sqrt a.β*(a.R j:ℝ)^(1/8:ℝ)

lemma terminal {a : Params} (num : Numeric a) (hb : 11616*a.C ≤ a.β) (j n : ℕ)
    (L : Laws (region (a.R j) n) (size a j)) :
    L.cost ∈ Icc 0 (a.C*a.β*(a.R j:ℝ)^3) := by
  have c := zero_lt_one.trans_le num.big
  have b : 1 ≤ a.β := by linarith [num.big]
  have p := zero_lt_one.trans_le b
  have h := initial_le num j
  have r : 1 ≤ (a.R j:ℝ) := by nlinarith
  have k := region_count (by exact_mod_cast r : 1 ≤ a.R j) n
  have e : ((edges (region (a.R j) n)).card : ℝ) ≤ 726*(a.R j:ℝ)^2 := by exact_mod_cast k
  have d : 11616*a.C*((a.R j:ℝ)^(1/8:ℝ))^2 ≤ a.R j := by
    have g := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq p.le] at g
    have t : ((a.R j:ℝ)^(1/8:ℝ))^2 ≤ Real.sqrt (a.R j) := by
      rw [← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le r (by norm_num)
    exact (mul_le_mul (hb.trans g) t (sq_nonneg _) (by positivity)).trans_eq (Real.mul_self_sqrt
      (by positivity))
  refine ⟨L.cost_bound.1,L.cost_bound.2.trans
    ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans ?_)⟩
  simp only [size,mul_pow,Real.sq_sqrt p.le]
  linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ a.C*a.β*(a.R j:ℝ)^2)]

end Orient.Swap.Str
