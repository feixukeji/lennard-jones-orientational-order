import Order.ProductJets
import Orient.Swap.LogTail

/-! Absolute bounds for finite sums with few positive terms at the identity.
Zero terms are kept in the differentiated sum, with derivative bound zero. -/
noncomputable section
open LJ Finset Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Prelim

def degree (d : ℕ) := max (d+(d+1)*d) (d+1) + 1

theorem loss_estimate (d : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, loss R d x * x ≤ R^degree d := by
  filter_upwards [eventually_ge_atTop (5:ℝ),eventually_ge_atTop ((2:ℝ)^d*d.factorial)]
    with R hr hf
  intro x hx
  have one : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le one
  let k := max (d+(d+1)*d) (d+1)
  have th : 1+threshold (R^d) 0 0 ≤ R^(d+1) := by
    rw [threshold,abs_of_pos (pow_pos rp _),abs_zero,pow_succ]
    linarith only [one_le_pow₀ one (n := d),mul_le_mul_of_nonneg_left hr (pow_pos rp d).le]
  have main : R^d*(1+threshold (R^d) 0 0)^d*x ≤ R^k := by
    calc
      _ ≤ R^d*(R^(d+1))^d*1 := by
        have nn : 0 ≤ 1+threshold (R^d) 0 0 := by unfold threshold; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn th d) (by positivity))
          hx.2 hx.1 (by positivity)
      _ = R^(d+(d+1)*d) := by rw [mul_one,← pow_mul,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ one (le_max_left ..)
  have tail : R^d*2^d*d.factorial ≤ R^k := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hf (pow_pos rp d).le).trans
      ((pow_succ R d).symm.le.trans (pow_le_pow_right₀ one (le_max_right ..)))
  have h := log_tail (m := d) (P := R^d) (g := 0) (v := 0) (pow_pos rp d).le le_rfl hx.1
  rw [sub_zero,Real.exp_zero,mul_one] at h
  refine h.trans ((add_le_add main tail).trans ?_)
  rw [← two_mul,degree,pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_pos rp k).le

private lemma sum_bound {ι : Type} (S : Finset ι) (g : ι → Fun) {X : Cloud} (b : ι → ℝ)
    (h : ∀ i ∈ S, Bound X 8 (g i) (b i)) :
    Bound X 8 (fun u => ∑ i ∈ S, g i u) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero_bound X 8
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sparse_sum {ι : Type} {R : ℝ} {d : ℕ} {X : Cloud}
    (S : Finset ι) (g : ι → Fun) (hr : 0 ≤ R)
    (loss_le : ∀ x ∈ Set.Icc (0:ℝ) 1, loss R d x * x ≤ R^degree d)
    (h : ∀ i ∈ S, RelativeCut X R d (g i))
    (cnt : ((S.filter fun i => 0 < g i id).card:ℝ) ≤ R^6) :
    Bound X 8 (fun u => ∑ i ∈ S, g i u) (R^(6+degree d)) := by
  let b := fun i => loss R d (g i id) * g i id
  let T := S.filter fun i => 0 < g i id
  refine (sum_bound S g b (fun i hi => (h i hi).2)).weaken ?_
  have eq : ∑ i ∈ T, b i = ∑ i ∈ S, b i := by
    refine sum_subset (filter_subset _ _) fun i hi out => ?_
    have zero := le_antisymm (le_of_not_gt fun pos => out (mem_filter.mpr ⟨hi,pos⟩)) (h i hi).1.1
    unfold b
    rw [zero,mul_zero]
  rw [← eq,pow_add]
  refine (sum_le_sum (s := T) (g := fun _ => R^degree d)
    (fun i hi => loss_le _ (h i (mem_filter.mp hi).1).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right cnt (pow_nonneg hr _)

end Orient.Swap.Jet.Prelim
