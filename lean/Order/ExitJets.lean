import Order.ExitJetsIntegral

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

namespace Exit

private lemma range_bound {X : Cloud} {K : ℝ} (f : ℕ → Fun) (j : ℕ)
    (h : ∀ i < j, Bound X 8 (f i) K) :
    Bound X 8 (fun u => ∑ i ∈ Finset.range j, f i u) (j*K) := by
  induction j with
  | zero => simpa using zero_bound X 8
  | succ j ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).add (h j (Nat.lt_succ_self j))

variable {a : Params} {U : Correction} {i j d : ℕ} {p : Period} {z : Plane}
  {C A : Cloud}

-- Historical terms compare against the exterior itself. This is the
-- same local change as at the current level with an empty second patch.
theorem history (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (jets : preliminaryJets a U j d p) (ij : i ≤ j)
    (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (near : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) (X : Cloud) :
    Bound X 8 (fun u => (run a U).exitRate i p (Run.move p u C ∪ A) -
      (run a U).exitRate i p (Run.move p u C)) ((a.R j:ℝ)^(exitDegree d)) := by
  have cs : separated p a.η C := fun _ hx _ hy =>
    sep _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy)
  simpa only [localMove, Bool.false_eq_true, ↓reduceIte, Finset.union_empty] using
    difference (B := ∅) n v c s sc rate sp hp hz jets ij sep (by simpa using cs)
      dis (by simp) dom (by simp) near (by simp) false X

private lemma patch_card (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sep : separated p a.η (C ∪ A)) (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (near : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) :
    A.card ≤ (a.R j)^3 := by
  have sa : separated p a.η A := fun _ hx _ hy =>
    sep _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy)
  rw [← Finset.card_image_of_injOn (up_inj (z := z) dom)]
  refine rs.card n v (z := z) (up_sep sa z) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have k := zero_lt_one.trans_le (K_large a)
  exact (near y hy).trans (by gcongr; norm_num)

def totalDegree (d : ℕ) := max 5 (exitDegree d+1) + 1

theorem chemical (n : Numeric a) (v : a.Valid) (c : a.Cold) (s : TestScale a)
    (sc : LocalScale a) (rate : RateScale a) (rs : RefillScale a) (sp : (run a U).Spaced j)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (jets : preliminaryJets a U j d p) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (near : ∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) (X : Cloud) :
    Bound X 8 (fun u => (run a U).chem j p (Run.move p u C ∪ A) -
      (run a U).chem j p (Run.move p u C)) ((a.R j:ℝ)^(totalDegree d)) := by
  let r := run a U
  let R := (a.R j:ℝ)
  let m := max 5 (exitDegree d+1)
  have hr : 2 ≤ R := (show 2 ≤ a.β by linarith [n.big, n.cold]).trans (radius_ge n j)
  have one : 1 ≤ R := by linarith
  have price : |a.β*a.μ*A.card| ≤ R^m := by
    have cnt : (A.card:ℝ) ≤ R^3 := by unfold R; exact_mod_cast patch_card rs n v sep dom near
    have b : a.β ≤ R := radius_ge n j
    rw [abs_mul, abs_mul, abs_of_pos c.1, Nat.abs_cast]
    refine (mul_le_mul (mul_le_mul b (rs.chem.trans b) (abs_nonneg _) (by positivity))
      cnt (by positivity) (by positivity)).trans ?_
    rw [← pow_two, ← pow_add]
    exact pow_le_pow_right₀ one (le_max_left 5 _)
  let f (i : ℕ) : Fun := fun u =>
    r.exitRate i p (Run.move p u C ∪ A) - r.exitRate i p (Run.move p u C)
  have prev : Bound X 8 (fun u => ∑ i ∈ Finset.range j, f i u) (R^m) := by
    have cnt : (j:ℝ) ≤ R := Nat.cast_le.mpr
      ((Nat.le_succ j).trans ((n.step j).trans (bit_count one).2))
    refine (range_bound f j (fun i hi =>
      history n v c s sc rate sp hp hz jets hi.le sep dis dom near X)).weaken ?_
    refine (mul_le_mul_of_nonneg_right cnt (pow_nonneg (zero_le_one.trans one) _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (le_max_right _ _)
  refine (sub_power hr ((fixed_bound X _ 8).weaken price) prev).congr ?_
  filter_upwards [mixed_near v.2.2.1 sep dis dom] with u hu
  change a.β*a.μ*A.card - (∑ i ∈ Finset.range j, f i u) =
    r.chem j p (Run.move p u C ∪ A) - r.chem j p (Run.move p u C)
  simp only [f, Run.chem, Finset.card_union_of_disjoint hu.2.2, Nat.cast_add,
    Finset.sum_sub_distrib, show r.a = a from rfl]
  ring

end Exit

theorem exit_jets (w : Window) (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → preliminaryJets a U j d p →
      ∀ z ∈ p.domain, exitJets a U j D p z := by
  refine ⟨Exit.totalDegree d, ?_⟩
  filter_upwards [test_scale w, local_scale w, rate_scale w, refill_scale w] with a s sc rate rs
  intro n v c U j sp p hp jets z hz C A B dom sa sb da db near X moving
  have ma (x) (hx : x ∈ A) := dom x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have mb (x) (hx : x ∈ B) := dom x (Finset.mem_union_right _ hx)
  have na (x) (hx : x ∈ A) := near x (Finset.mem_union_left _ hx)
  have nb (x) (hx : x ∈ B) := near x (Finset.mem_union_right _ hx)
  refine ⟨Exit.chemical n v c s sc rate rs sp hp hz jets sa da ma na X, ?_⟩
  refine (Exit.difference n v c s sc rate sp hp hz jets le_rfl sa sb da db ma mb na nb moving X).weaken ?_
  exact pow_le_pow_right₀ (rs.one n j) ((Nat.le_succ _).trans
    ((le_max_right 5 _).trans (Nat.le_succ _)))

end Orient.Swap.Jet
