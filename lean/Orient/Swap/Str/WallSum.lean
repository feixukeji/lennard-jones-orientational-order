import Orient.Swap.Str.Contrasts
import Orient.Swap.Str.Columns

/-! Sum the two wall estimates with multiplicity. At an endpoint the
secant from the input to the half-margin pays for a small absolute error;
in the interior the quadratic estimate is charged to the ideal only. -/
noncomputable section
open Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

lemma secant {x y δ ε : ℝ} (d : 0 < δ) (e : 0 ≤ ε) (small : 2*ε ≤ δ)
    (margin : x ≤ 1-δ) (near : y ≤ x+ε) :
    y < 1 ∧ ψ y ≤ ψ x + (2*ε/δ)/((δ/2)^8) := by
  let t := 2*ε/δ
  have a : 0 ≤ t := by unfold t; positivity
  have b : t ≤ 1 := (div_le_one d).mpr small
  have eq : t*δ = 2*ε := div_mul_cancel₀ _ d.ne'
  have hx : x ∈ Iio (1:ℝ) := show x < 1 by linarith
  have hz : 1-δ/2 ∈ Iio (1:ℝ) := show 1-δ/2 < 1 by linarith
  have l : y ≤ (1-t)*x+t*(1-δ/2) := by
    linarith [mul_le_mul_of_nonneg_left margin a]
  have u : (1-t)*x+t*(1-δ/2) ∈ Iio (1:ℝ) :=
    (convex_Iio _ ) hx hz (sub_nonneg.mpr b) a (by ring)
  have v := wall_convex.2 hx hz (sub_nonneg.mpr b) a (by ring)
  simp only [smul_eq_mul] at v
  have cap : ψ (1-δ/2) ≤ 1/(δ/2)^8 := by
    rw [ψ_formula hz,sub_sub_cancel]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold expNegInvGlue
    split
    · norm_num
    next h => exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
  have n : 0 ≤ ψ x := ENNReal.toReal_nonneg
  refine ⟨l.trans_lt u,((wall_mono (l.trans_lt u) u l).trans v).trans ?_⟩
  change _ ≤ ψ x + t/_
  have k := mul_le_mul_of_nonneg_left cap a
  rw [← mul_div_assoc,mul_one] at k
  linarith only [mul_nonneg a n,k]

def Alternative (x y p : MatrixSpace) (δ ε cost : ℝ) : Prop :=
  p = x ∨ p = y ∨
    (‖x‖ ≤ 1-δ ∧ ‖y‖ ≤ 1-δ ∧ (‖p-x‖ ≤ ε ∨ ‖p-y‖ ≤ ε)) ∨
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧
      let u := p-(a • x+b • y)
      ‖u‖ < min a b * ((1-‖y‖)/4) ∧ ‖u‖^2/(a*b) ≤ cost

def endpointCost (δ ε : ℝ) := 2*((2*ε/δ)/((δ/2)^8))

private lemma near_end {x y p q : MatrixSpace} {δ ε : ℝ}
    (d : 0 < δ) (e : 0 ≤ ε) (small : 2*ε ≤ δ)
    (hx : ‖x‖ ≤ 1-δ) (hy : ‖y‖ ≤ 1-δ) (s : p+q = x+y) (close : ‖p-x‖ ≤ ε) :
    ‖p‖ < 1 ∧ ‖q‖ < 1 ∧ ψ ‖p‖ + ψ ‖q‖ ≤ ψ ‖x‖ + ψ ‖y‖ + endpointCost δ ε := by
  have f : ‖q-y‖ ≤ ε := by
    rw [show q-y = -(p-x) by rw [neg_sub,sub_eq_sub_iff_add_eq_add,add_comm q]; exact s,norm_neg]
    exact close
  have a := secant d e small hx (show ‖p‖ ≤ ‖x‖+ε by linarith [norm_sub_norm_le p x])
  have b := secant d e small hy (show ‖q‖ ≤ ‖y‖+ε by linarith [norm_sub_norm_le q y])
  exact ⟨a.1,b.1,by unfold endpointCost; linarith [a.2,b.2]⟩

lemma wall_cases : ∃ K : ℝ, 0 < K ∧ ∀ {δ ε : ℝ}, 0 < δ → 0 ≤ ε → 2*ε ≤ δ →
    ∀ x y p q : MatrixSpace, ∀ cost : ℝ, 0 ≤ cost →
      ‖x‖ < 1 → ‖y‖ < 1 → p+q = x+y → Alternative x y p δ ε cost →
      ‖p‖ < 1 ∧ ‖q‖ < 1 ∧ ψ ‖p‖ + ψ ‖q‖ ≤
        ψ ‖x‖ + ψ ‖y‖ + endpointCost δ ε + K*wallH y*cost := by
  obtain ⟨K,hk,w⟩ := wall_change (E := MatrixSpace)
  refine ⟨K,hk,fun {δ ε} d e small x y p q cost c hx hy sum cases => ?_⟩
  have g : 0 ≤ wallH y := by unfold wallH; split <;> positivity
  have u := mul_nonneg (mul_nonneg hk.le g) c
  have v : 0 ≤ endpointCost δ ε := by unfold endpointCost; positivity
  rcases cases with rfl|rfl|⟨a,b,r|r⟩|⟨a,b,ha,hb,t,h,z⟩
  · obtain rfl := add_left_cancel sum
    exact ⟨hx,hy,by linarith⟩
  · rw [add_comm x] at sum
    obtain rfl := add_left_cancel sum
    exact ⟨hy,hx,by linarith⟩
  · obtain ⟨f,j,k⟩ := near_end d e small a b sum r
    exact ⟨f,j,by linarith⟩
  · rw [add_comm x] at sum
    obtain ⟨f,j,k⟩ := near_end d e small b a sum r
    exact ⟨f,j,by linarith⟩
  obtain ⟨f,j,k⟩ := w _ _ _ _ _ ha hb t hx hy h
  have eq : b • x + a • y - (p-(a • x+b • y)) = q := by
    apply add_left_cancel (a := p)
    rw [sum]
    calc
      _ = (a+b) • x + (a+b) • y := by simp only [add_smul]; abel
      _ = x+y := by rw [t,one_smul,one_smul]
  rw [add_sub_cancel,eq] at k
  rw [add_sub_cancel] at f
  rw [eq] at j
  have z' := mul_le_mul_of_nonneg_left z (mul_nonneg hk.le g)
  rw [← mul_div_assoc] at z'
  exact ⟨f,j,by linarith⟩

variable {a : Params} {j R k : ℕ} {both : Bool}

def weightRow (a : Params) (j : ℕ) (w : Lattice → Index a j → ℝ)
    (s : Index a j → ℝ) (i : Index a j) (V : Finset Lattice) (χ : Lattice → ℝ)
    (x y : Patch) :=
  ∑ v ∈ V, w v i * s i * χ v * ‖x v-y v‖^2

def load (a : Params) (j : ℕ) (w : Lattice → Index a j → ℝ)
    (s : Index a j → ℝ) (y : Patch) (v : Lattice) :=
  ∑ i, w v i*(s i*wallH (argument a j i y))

theorem wall_sum : ∃ K : ℝ, 0 < K ∧ ∀ {δ ε : ℝ}, 0 < δ → 0 ≤ ε → 2*ε ≤ δ →
    ∀ {a : Params} {R k : ℕ} {both : Bool}, 0 < a.b →
    ∀ (U : Correction) (j : ℕ) (p : Period) (ν : Channel)
    (w : Lattice → Index a j → ℝ) (s : Index a j → ℝ) (V : Finset Lattice)
    (χ : Lattice → ℝ) (B : ℝ), ∀ x y : Patch,
    let P := exchange R k both x y
    let Q := exchange R k both y x
    let arg := argument a j
    (∀ i, ‖arg i x‖ < 1 ∧ ‖arg i y‖ < 1 ∧
      0 ≤ B*weightRow a j w s i V χ x y ∧
      Alternative (arg i x) (arg i y) (arg i P) δ ε (B*weightRow a j w s i V χ x y)) →
    (∀ i, ‖arg i P‖ < 1 ∧ ‖arg i Q‖ < 1) ∧
    let W := barriers (run a U) j p ν
    W P + W Q - (W x + W y) ≤ K*B*(∑ v ∈ V, load a j w s y v * χ v * ‖x v-y v‖^2) +
      (indices a j).length * endpointCost δ ε := by
  obtain ⟨K,hk,t⟩ := wall_cases
  refine ⟨K,hk,?_⟩
  intro δ ε d e small a R k both hb U j p ν w s V χ B x y P Q arg h
  have step (i) := t d e small (arg i x) (arg i y) (arg i P) (arg i Q) _ (h i).2.2.1 (h i).1
    (h i).2.1 (argument_total i x y) (h i).2.2.2
  refine ⟨fun i => ⟨(step i).1,(step i).2.1⟩,?_⟩
  have m : ∑ i, K*wallH (arg i y)*(B*weightRow a j w s i V χ x y) =
      K*B*(∑ v ∈ V, load a j w s y v * χ v * ‖x v-y v‖^2) := by
    simp only [weightRow,load,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by unfold arg; ring
  have g := Finset.sum_le_sum (s := Finset.univ) fun i _ => (step i).2.2
  simp only [Finset.sum_add_distrib,m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Index,Fintype.card_fin] at g
  dsimp only
  simp only [barrier_sum hb]
  unfold arg at g
  linarith only [g]

end Orient.Swap.Str
