import Orient.Thin.Stability

/-! Tree estimate for a rooted connected coefficient. Its one-particle
inputs can be signed, with different bounds at the different vertices. -/
noncomputable section
open Finset Filter Topology LJ LJ.Local LJ.Exp
open scoped BigOperators Classical
namespace Orient.Thin.Cluster
variable {ι κ α : Type*} [DecidableEq ι]

def scale (b : ι → ℝ) (f : Finset ι → ℝ) (A : Finset ι) := (∏ i ∈ A, b i) * f A

lemma scale_conv (b : ι → ℝ) (f g : Finset ι → ℝ) :
    conv (scale b f) (scale b g) = scale b (conv f g) := by
  funext A
  rw [scale,conv,conv,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [scale,scale,← prod_sdiff (f := b) (mem_powerset.mp hc)]
  ring

lemma scale_inv (b : ι → ℝ) {f : Finset ι → ℝ} (hf : f ∅ = 1) :
    invSeq (scale b f) = scale b (invSeq f) := by
  have h0 : scale b f ∅ = 1 := by simp [scale,hf]
  have h1 : scale b unitSeq = unitSeq := by
    funext A; by_cases ha : A = ∅ <;> simp [scale,unitSeq,ha]
  calc
    _ = conv (invSeq (scale b f)) (conv (scale b f) (scale b (invSeq f))) := by
      rw [scale_conv,conv_inv hf,h1,conv_unit]
    _ = _ := by rw [← conv_assoc,conv_comm (invSeq _),conv_inv h0,conv_comm,conv_unit]

lemma scale_rooted (b : ι → ℝ) {f : Finset ι → ℝ} (hf : f ∅ = 1)
    {T : Finset ι} {a : ι} (ha : a ∈ T) :
    rooted (scale b f) a (T.erase a) = (∏ i ∈ T, b i) * rooted f a (T.erase a) := by
  simp only [rooted,quotient,conv,scale_inv b hf,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  have hn : a ∉ C := fun h => notMem_erase _ _ (mem_powerset.mp hc h)
  rw [scale,scale,prod_insert hn,← mul_prod_erase _ _ ha,
    ← prod_sdiff (f := b) (mem_powerset.mp hc)]
  ring

variable [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α]
  {T : Finset ι} {a : ι} {H : Finset ι → ℝ} {g K : ι → ι → ℝ}
  {S : ι → Set κ} {b : ι → ℝ} {c : ℝ} {F : ι → (κ → α) → ℝ}

theorem weighted_bound (hs : Stable T H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Link (S i) (S j) (g i j) (K i j))
    (hF : ∀ i, Reads (S i) (F i)) (hb : ∀ i, 0 < b i) (hf : ∀ i u, |F i u| ≤ b i)
    (ha : a ∈ T) :
    |rooted (moment H F) a (T.erase a)| ≤
      (∏ i ∈ T, b i) * (c^T.card * forestSum K {a} (T.erase a)) := by
  let G := fun i t => F i t / b i
  have hg (i) : Reads (S i) (G i) := fun t u he => congrArg (· / b i) (hF i t u he)
  have h1 (i u) : |G i u| ≤ 1 := by
    rw [show G i u = _ from rfl,abs_div,abs_of_pos (hb i)]
    exact (div_le_one (hb i)).mpr (hf i u)
  have h2 : moment H G ∅ = 1 := by simp [moment_apply,hs.empty]
  have e : moment H F = scale b (moment H G) := by
    funext A
    rw [scale,moment_apply,moment_apply,mul_left_comm]
    refine congrArg (H A * ·) ?_
    rw [mul_expect]
    refine expect_congr rfl fun u _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (mul_div_cancel₀ (F i u) (hb i).ne').symm
  have h3 := (prod_nonneg (s := T) fun i _ => (hb i).le)
  rw [e,scale_rooted b h2 ha,abs_mul,abs_of_nonneg h3]
  exact mul_le_mul_of_nonneg_left (rooted_bound hs hK hl hg h1 ha) h3

lemma forest_scale (K : ι → ι → ℝ) (c : ℝ) (A B : Finset ι) :
    forestSum (fun i j => c * K i j) A B = c^B.card * forestSum K A B := by
  simp only [forestSum,prod_mul_distrib,prod_const,mul_sum]

def kernel6 (p : Period) (y : ι → Plane) (i j : ι) := K6 p (y i) (y j)

structure Constants (w : Window) (B D : ℝ) : Prop where
  hB : 0 < B
  hD : 0 < D
  stable : StableEnergy w B
  budget : PairBudget w D

lemma constants (w : Window) : ∃ B D, Constants w B D := by
  obtain ⟨B,hB,hs⟩ := stable_energy w
  obtain ⟨D,hD,hp⟩ := pair_budget w
  exact ⟨B,D,hB,hD,hs,hp⟩

variable {w : Window} {B D η β μ : ℝ} {p : Period} {y : ι → Plane} {k : ℕ} {x : Args k}

theorem Constants.bound (h : Constants w B D) (hp : 4 < p.L) (hβ : 1 ≤ β)
    (hm : μ ≤ w.hi) (hη : η ≤ 1/2) (hi : Function.Injective y) (hy : ∀ i, y i ∈ p.domain)
    {F : ι → (Fin k ⊕ ι → α) → ℝ} (hF : ∀ i, Reads (support η p x y i) (F i))
    (hb : ∀ i, 0 < b i) (hf : ∀ i u, |F i u| ≤ b i) (ha : a ∈ T) :
    |rooted (moment (gasWeight w β μ p y) F) a (T.erase a)| ≤
      (∏ i ∈ T, b i) * (Real.exp ((B+D)*β)^T.card * forestSum (kernel6 p y) {a} (T.erase a)) := by
  let R := Real.exp (D*β)
  let K := fun i j => R * kernel6 p y i j
  have hK (i j) : 0 ≤ K i j := mul_nonneg (Real.exp_pos _).le (K6_pos _ _ _).le
  have hl : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Link (support η p x y i)
      (support η p x y j) (link w β p y i j) (K i j) := by
    intro i _ j _ hne
    obtain ⟨h1,h2⟩ := h.budget hp hβ (y j) (y i)
    unfold K kernel6
    rw [K6_symm]
    refine ⟨h1,fun he => h2 ?_⟩
    rw [d_symm]
    linarith [overlap_near hne he]
  refine (weighted_bound (gas_stable h.stable hp (by linarith : 0 ≤ β) hm hi hy T)
    hK hl hF hb hf ha).trans ?_
  unfold K
  rw [forest_scale,add_mul,Real.exp_add,mul_pow,← mul_assoc (Real.exp (B*β)^T.card)]
  have hr : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg h.hD.le (by linarith))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr card_erase_le) (by positivity))
    (forest_nonneg (fun _ _ => (K6_pos _ _ _).le) _ _)) (prod_nonneg fun _ _ => (hb _).le)

end Orient.Thin.Cluster
