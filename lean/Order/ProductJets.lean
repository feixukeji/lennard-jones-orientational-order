import Orient.Swap.Raw.Point

noncomputable section
open LJ Finset Filter Set Topology
open scoped Classical
namespace Orient.Swap.Jet

-- Only the cutoff functions and smoothed local energies use the extra
-- derivative. It gives continuity of the seventh coordinate derivatives.
def RelativeCut (X : Cloud) (R : ℝ) (d : ℕ) (g : Fun) :=
  g id ∈ Set.Icc (0:ℝ) 1 ∧ Bound X 8 g (loss R d (g id) * g id)

def TwoCuts (X : Cloud) (R : ℝ) (d : ℕ) (g : Fun) :=
  RelativeCut X R d g ∧ RelativeCut X R d (fun u => 1-g u)

private lemma sum_bound {ι : Type} (I : Finset ι) (f : ι → Fun) {X : Cloud} {k : ℕ} {A : ℝ}
    (b : ∀ i ∈ I, Bound X k (f i) A) :
    Bound X k (fun u => ∑ i ∈ I, f i u) (I.card * A) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_bound X k
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm ((I.card:ℝ)*A)]
    exact (b i (Finset.mem_insert_self ..)).add
      (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

private lemma absorb_loss {R : ℝ} {a d k D : ℕ} (hr : 1 ≤ R)
    (hd : d ≤ D) (h : a+d*k ≤ D) (x : ℝ) :
    R^a * (loss R d x)^k ≤ loss R D x := by
  have rp := zero_le_one.trans hr
  have l : 1+max 0 (R^d-Real.log x) ≤ 1+max 0 (R^D-Real.log x) := by
    gcongr
  unfold loss
  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hr h)
    ((pow_le_pow_left₀ (by positivity) l _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) (by omega)))
    (by positivity) (by positivity)

private lemma cut_mono {X : Cloud} {R : ℝ} {d D : ℕ} {g : Fun}
    (hr : 1 ≤ R) (hd : d ≤ D) (h : RelativeCut X R d g) : RelativeCut X R D g := by
  have l : loss R d (g id) ≤ loss R D (g id) := by
    simpa using absorb_loss (a := 0) (k := 1) hr hd (by simpa using hd) (g id)
  exact ⟨h.1, h.2.weaken (mul_le_mul_of_nonneg_right l h.1.1)⟩

-- Set the tail scale to log s, where s is the full sum. The exponential
-- remainder then carries the same factor s as the main term.
private lemma summand_loss {R x s : ℝ} {d : ℕ} (hr : 2 ≤ R)
    (hc : (3:ℝ)^d ≤ R) (hf : (2:ℝ)^d*d.factorial ≤ R)
    (hx : 0 ≤ x) (xs : x ≤ s) (hs : s ≤ 1) :
    loss R d x * x ≤ R^2 * loss R d s * s := by
  rcases (hx.trans xs).eq_or_lt with zero|pos
  · rw [le_antisymm (xs.trans zero.ge) hx, ← zero, mul_zero, mul_zero]
  have rp : 0 < R := by linarith
  let M := 1+max 0 (R^d-Real.log s)
  have hm : 1 ≤ M := le_add_of_nonneg_right (le_max_left _ _)
  have nn : 0 ≤ loss R d s := by unfold loss; positivity
  have th : 1+threshold (R^d) 0 (Real.log s) ≤ 3*M := by
    rw [threshold, abs_of_pos (pow_pos rp d), abs_of_nonpos (Real.log_nonpos pos.le hs)]
    unfold M
    linarith only [le_max_right (0:ℝ) (R^d-Real.log s), le_max_left (0:ℝ) (R^d-Real.log s)]
  have main : R^d*(1+threshold (R^d) 0 (Real.log s))^d ≤ R * loss R d s := by
    calc
      _ ≤ R^d*(3*M)^d := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold threshold; positivity) th _) (by positivity)
      _ = 3^d*loss R d s := by rw [mul_pow]; unfold M loss; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc nn
  have rem : R^d*2^d*d.factorial ≤ R * loss R d s := by
    rw [show R^d*2^d*d.factorial = (2^d*d.factorial)*R^d by ring]
    exact mul_le_mul hf (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm))
      (by positivity) rp.le
  have tail := log_tail (P := R^d) (g := Real.log s) (v := 0) (m := d)
    (pow_pos rp d).le le_rfl hx
  rw [sub_zero, Real.exp_log pos] at tail
  refine tail.trans ((add_le_add (mul_le_mul main xs hx (by positivity))
    (mul_le_mul_of_nonneg_right rem pos.le)).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R * loss R d s * s)).trans_eq
    (by ring)

theorem sum_jets (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ {ι : Type} (I : Finset ι) (X : Cloud) (f : ι → Fun), (I.card:ℝ) ≤ R^e →
      (∀ i ∈ I, RelativeCut X R d (f i)) → (∑ i ∈ I, f i id) ≤ 1 →
      RelativeCut X R D (fun u => ∑ i ∈ I, f i u) := by
  refine ⟨e+2+d, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop ((3:ℝ)^d),
    eventually_ge_atTop ((2:ℝ)^d*d.factorial)] with R hr hc hf
  intro ι I X f card h small
  let s := ∑ i ∈ I, f i id
  have nn (i) (hi : i ∈ I) := (h i hi).1.1
  have sn : 0 ≤ s := Finset.sum_nonneg nn
  have b (i) (hi : i ∈ I) : Bound X 8 (f i) (R^2 * loss R d s * s) :=
    (h i hi).2.weaken (summand_loss hr hc hf (nn i hi) (Finset.single_le_sum nn hi) small)
  refine ⟨⟨sn, small⟩, (sum_bound I f b).weaken ?_⟩
  have r : 1 ≤ R := by linarith
  have le : R^(e+2)*loss R d s ≤ loss R (e+2+d) s := by
    simpa only [pow_one] using absorb_loss (a := e+2) (k := 1) r
      (show d ≤ e+2+d by omega) (by omega) s
  have ln : 0 ≤ loss R d s := by unfold loss; positivity
  refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ R^2 * loss R d s * s)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right le sn

-- Differentiate the product once, on the common neighbourhood for the
-- given direction. All numerical estimates below are made at id only.
private lemma product_rule {ι : Type} (I : Finset ι) (f : ι → Fun) {X : Cloud}
    (smooth : ∀ i ∈ I, SmoothAt X (f i)) (o : Dir) (ho : Allowed X o) :
    ∀ᶠ u in 𝓝 (id : Map), HasDerivAt (fun t => ∏ i ∈ I, f i (line u o t))
      (∑ i ∈ I, (∏ j ∈ I.erase i, f j u) * diff o (f i) u) 0 := by
  have all : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ I,
      DifferentiableAt ℝ (fun t => f i (line u o t)) 0 :=
    I.eventually_all.mpr fun i hi => smooth i hi o ho
  filter_upwards [all] with u hu
  have der (i) (hi : i ∈ I) :
      HasDerivAt (fun t => f i (line u o t)) (diff o (f i) u) 0 := (hu i hi).hasDerivAt
  simpa only [at_zero, smul_eq_mul] using HasDerivAt.fun_finsetProd der

-- L pays for the number of differentiated summands and the binary
-- product rule. Both L and the common relative bound K are charged
-- once per derivative, independently of the size of the product.
private lemma product_bound {ι : Type} {X : Cloud} (f : ι → Fun) {K L : ℝ}
    (hk : 1 ≤ K) (hl : 1 ≤ L) (k : ℕ) (I : Finset ι) (card : (I.card:ℝ)*2^k ≤ L)
    (nn : ∀ i ∈ I, 0 ≤ f i id) (b : ∀ i ∈ I, Bound X k (f i) (K*f i id)) :
    Bound X k (fun u => ∏ i ∈ I, f i u) ((L*K)^k * ∏ i ∈ I, f i id) := by
  induction k generalizing I with
  | zero => rw [Bound, pow_zero, one_mul, abs_of_nonneg (Finset.prod_nonneg nn)]
  | succ k ih =>
    have down (i) (hi : i ∈ I) := (b i hi).down
    simp only [Bound] at b
    have rule := product_rule I f (X := X) fun i hi => (b i hi).2.1
    let P := ∏ i ∈ I, f i id
    have pn : 0 ≤ P := Finset.prod_nonneg nn
    rw [Bound]
    refine ⟨?_, fun o ho => (rule o ho).mono fun _ h => h.differentiableAt, ?_⟩
    · rw [abs_of_nonneg pn]
      exact le_mul_of_one_le_left pn (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hl hk))
    intro o ho
    have count : (I.card:ℝ)*2^k ≤ L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_succ k)) (Nat.cast_nonneg _)).trans card
    let term (i : ι) : Fun := fun u => (∏ j ∈ I.erase i, f j u) * diff o (f i) u
    have terms (i) (hi : i ∈ I) :
        Bound X k (term i) (2^k * ((L*K)^k * K * P)) := by
      have ci : ((I.erase i).card:ℝ)*2^k ≤ L :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (I.erase_subset i)))
          (by positivity)).trans count
      have rest := ih (I.erase i) ci (fun _ m => nn _ (Finset.mem_of_mem_erase m))
        (fun _ m => down _ (Finset.mem_of_mem_erase m))
      refine (rest.mul ((b i hi).2.2 o ho)).weaken (le_of_eq ?_)
      unfold P
      rw [← Finset.prod_erase_mul I (fun j => f j id) hi]
      ring
    refine ((sum_bound I term terms).weaken ?_).congr
      ((rule o ho).mono fun _ h => h.deriv.symm)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (L*K)^k*K*P)).trans_eq ?_
    change L * ((L*K)^k*K*P) = (L*K)^(k+1)*P
    rw [pow_succ]
    ring

-- A positive product is no larger than any factor. At zero we can use
-- any finite common bound: the product in product_bound still vanishes.
private lemma common_loss {ι : Type} (I : Finset ι) (x : ι → ℝ) {R : ℝ} (d : ℕ)
    (hr : 1 ≤ R) (hx : ∀ i ∈ I, x i ∈ Icc (0:ℝ) 1) :
    let p := ∏ i ∈ I, x i
    ∃ K : ℝ, 1 ≤ K ∧ (∀ i ∈ I, loss R d (x i) ≤ K) ∧ (p ≠ 0 → K = loss R d p) := by
  intro p
  have rp := zero_le_one.trans hr
  by_cases z : p = 0
  · have nn (i) (_ : i ∈ I) : 0 ≤ loss R d (x i) := by unfold loss; positivity
    refine ⟨1 + ∑ i ∈ I, loss R d (x i), le_add_of_nonneg_right (Finset.sum_nonneg nn),
      fun i hi => ?_, fun ne => (ne z).elim⟩
    exact (Finset.single_le_sum nn hi).trans (le_add_of_nonneg_left zero_le_one)
  have pos : 0 < p := lt_of_le_of_ne (Finset.prod_nonneg fun i hi => (hx i hi).1) (Ne.symm z)
  refine ⟨loss R d p, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
    (one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _))), ?_, fun _ => rfl⟩
  intro i hi
  have le : p ≤ x i := by
    unfold p
    rw [← Finset.mul_prod_erase I x hi]
    exact mul_le_of_le_one_right (hx i hi).1 (Finset.prod_le_one₀
      (fun j hj => (hx j (Finset.mem_of_mem_erase hj)).1)
      (fun j hj => (hx j (Finset.mem_of_mem_erase hj)).2))
  have l := Real.log_le_log pos le
  unfold loss
  gcongr

theorem prod_jets (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ {ι : Type} (I : Finset ι) (X : Cloud) (f : ι → Fun), (I.card:ℝ) ≤ R^e →
      (∀ i ∈ I, RelativeCut X R d (f i)) →
      RelativeCut X R D (fun u => ∏ i ∈ I, f i u) := by
  refine ⟨(e+1)*8+d*8, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^8)] with R hr
  intro ι I X f card h
  have r : 1 ≤ R := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hr
  have nn (i) (hi : i ∈ I) := (h i hi).1.1
  let p := ∏ i ∈ I, f i id
  have pn : 0 ≤ p := Finset.prod_nonneg nn
  obtain ⟨K, hk, le, eq⟩ := common_loss I (fun i => f i id) d r fun i hi => (h i hi).1
  have count : (I.card:ℝ)*2^8 ≤ R^(e+1) := by
    rw [pow_succ R e]
    exact mul_le_mul card hr (by positivity) (pow_nonneg (zero_le_one.trans r) e)
  have b := product_bound f hk (one_le_pow₀ r) 8 I count nn fun i hi =>
    (h i hi).2.weaken (mul_le_mul_of_nonneg_right (le i hi) (nn i hi))
  refine ⟨⟨pn, Finset.prod_le_one₀ nn fun i hi => (h i hi).1.2⟩, b.weaken ?_⟩
  change (R^(e+1)*K)^8 * p ≤ loss R ((e+1)*8+d*8) p * p
  by_cases z : p = 0
  · simp only [z, mul_zero, le_refl]
  rw [eq z, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (absorb_loss r (by omega) le_rfl p) pn

theorem both_jets (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ {ι : Type} (I : Finset ι) (X : Cloud) (f : ι → Fun), (I.card:ℝ) ≤ R^e →
      (∀ i ∈ I, TwoCuts X R d (f i)) →
      TwoCuts X R D (fun u => ∏ i ∈ I, f i u) := by
  obtain ⟨p, hp⟩ := prod_jets d e
  obtain ⟨s, hs⟩ := sum_jets p e
  refine ⟨max p s, ?_⟩
  filter_upwards [hp, hs, eventually_ge_atTop (1:ℝ)] with R prod sum hr
  intro ι I X f card h
  have accepted := prod I X f card fun i hi => (h i hi).1
  refine ⟨cut_mono hr (le_max_left _ _) accepted, cut_mono hr (le_max_right _ _) ?_⟩
  -- The first failure at i contributes one complemented factor and all
  -- earlier factors. It is itself a product with at most I.card entries.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let J (i : ι) := insert i (I.filter fun j => j < i)
  let g (i j : ι) : Fun := if j = i then fun u => 1-f i u else f j
  let fail (i : ι) : Fun := fun u => ∏ j ∈ J i, g i j u
  have cuts (i) (hi : i ∈ I) : RelativeCut X R p (fail i) := by
    have sub : J i ⊆ I := Finset.insert_subset hi (Finset.filter_subset _ _)
    refine prod (J i) X (g i) ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans card) ?_
    intro j hj
    unfold g
    split
    · exact (h i hi).2
    exact (h j (sub hj)).1
  have eq : (fun u => 1-∏ i ∈ I, f i u) = fun u => ∑ i ∈ I, fail i u := by
    funext u
    have expand := Finset.prod_one_sub_ordered I (fun i => 1-f i u)
    simp only [sub_sub_cancel] at expand
    rw [expand, sub_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    have off : i ∉ I.filter (fun j => j < i) := by simp
    unfold fail J
    rw [Finset.prod_insert off, show g i i u = 1-f i u by simp [g]]
    exact congrArg ((1-f i u) * ·) (Finset.prod_congr rfl fun j hj => by
      simp only [g, ite_eq_right (Finset.mem_filter.mp hj).2.ne])
  rw [eq]
  exact sum I X fail card cuts ((congrFun eq id).symm.le.trans (sub_le_self _ accepted.1.1))

end Orient.Swap.Jet
