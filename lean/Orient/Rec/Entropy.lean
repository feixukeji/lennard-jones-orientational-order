import Orient.Design.Basic

/-! §5.3. Finite entropy bounds on the support of a conditional law. -/
noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec

lemma entropy_sum {α : Type} {s : Finset α} {q f : α → ℝ} {t : ℝ}
    (hq : ∀ x ∈ s, 0 < q x) (hf : ∀ x ∈ s, 0 < f x)
    (hs : ∑ x ∈ s, q x = 1) (ht : ∑ x ∈ s, f x ≤ exp t) :
    -(∑ x ∈ s, q x * log (q x)) + ∑ x ∈ s, q x * log (f x) ≤ t := by
  have le (x) (hx : x ∈ s) :
      -(q x*log (q x)) + q x*log (f x) - q x*t ≤ f x * (exp t)⁻¹ - q x := by
    have u := hq x hx
    have v := hf x hx
    have h := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show 0 < f x * (exp t)⁻¹ / q x by positivity)) u.le
    rw [log_div (by positivity) u.ne',log_mul v.ne' (by positivity),log_inv,log_exp,
      sub_mul,sub_mul,div_mul_cancel₀ _ u.ne'] at h
    linarith
  have a := Finset.sum_le_sum le
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,hs] at a
  have b := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (exp_pos t).le)
  rw [mul_inv_cancel₀ (exp_pos t).ne'] at b
  linarith

def strings (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : (Fin n → Bool) → List Bool)

lemma strings_card (n : ℕ) : (strings n).card = 2^n := by
  rw [strings,Finset.card_image_of_injective _ List.ofFn_injective]
  simp

lemma strings_mem {s : List Bool} {n : ℕ} : s ∈ strings n ↔ s.length = n := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  rintro rfl
  exact Finset.mem_image.mpr ⟨s.get,Finset.mem_univ _,List.ofFn_get s⟩

theorem kraft {S : Finset (List Bool)}
    (hp : ∀ x ∈ S, ∀ y ∈ S, x <+: y → x = y) :
    ∑ x ∈ S, ((2:ℝ)^x.length)⁻¹ ≤ 1 := by
  let n := ∑ x ∈ S, x.length
  have ge (x) (hx : x ∈ S) : x.length ≤ n :=
    Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hx
  let F := fun x : List Bool => (strings (n-x.length)).image (x ++ ·)
  have card (x) : (F x).card = 2^(n-x.length) := by
    unfold F
    rw [Finset.card_image_of_injective _ (fun a b e => List.append_cancel_left e),strings_card]
  have ds : (S : Set (List Bool)).PairwiseDisjoint F := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp ht
    rcases List.append_eq_append_iff.mp e with ⟨l,t,_⟩|⟨l,t,_⟩
    · exact ne (hp y hy x hx ⟨l,t.symm⟩).symm
    exact ne (hp x hx y hy ⟨l,t.symm⟩)
  have ss : S.biUnion F ⊆ strings n := by
    intro z hz
    obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact strings_mem.mpr (by rw [List.length_append,strings_mem.mp ha,Nat.add_sub_of_le (ge x hx)])
  have e := Finset.card_le_card ss
  rw [Finset.card_biUnion ds,strings_card] at e
  simp_rw [card] at e
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  rw [one_mul,Finset.sum_mul]
  have e' := Nat.cast_le (α := ℝ) |>.mpr e
  push_cast at e'
  refine le_trans ?_ e'
  refine Finset.sum_le_sum fun x hx => ?_
  rw [inv_mul_le_iff₀ (by positivity),← pow_add,Nat.add_sub_of_le (ge x hx)]

lemma word_entropy {S : Finset (List Bool)} {q : List Bool → ℝ}
    (hp : ∀ x ∈ S, ∀ y ∈ S, x <+: y → x = y)
    (hq : ∀ x ∈ S, 0 < q x) (hs : ∑ x ∈ S, q x = 1) :
    -(∑ x ∈ S, q x * log (q x)) ≤ (∑ x ∈ S, q x * x.length) * log 2 := by
  have e := entropy_sum (f := fun x => ((2:ℝ)^x.length)⁻¹) (t := 0) hq
    (by intros; positivity) hs (by rw [exp_zero]; exact kraft hp)
  simp only [log_inv,log_pow,mul_neg,← mul_assoc,Finset.sum_neg_distrib,← Finset.sum_mul] at e
  linarith

section Bits
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prob (t : ι → ℝ) (i : ι) (b : Bool) := if b then t i else 1-t i
def bitLaw (t : ι → ℝ) (σ : ι → Bool) := ∏ i, prob t i (σ i)

lemma forced_bits {t : ι → ℝ} {s : Finset (ι → Bool)} {Z : Finset ι}
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) (hz : ∀ σ ∈ s, ∀ i ∈ Z, σ i = false) :
    ∑ σ ∈ s, bitLaw t σ ≤ ∏ i ∈ Z, (1-t i) := by
  let u := fun i b => if i ∈ Z ∧ b = true then 0 else prob t i b
  have nn (i) (b) : 0 ≤ u i b := by
    have h := ht i
    unfold u prob
    split_ifs <;> first | exact le_rfl | exact h.1 | exact sub_nonneg.mpr h.2
  calc
    _ = ∑ σ ∈ s, ∏ i, u i (σ i) := by
      refine Finset.sum_congr rfl fun σ hs => Finset.prod_congr rfl fun i _ => ?_
      have h : ¬ (i ∈ Z ∧ σ i = true) := fun h => Bool.false_ne_true ((hz σ hs i h.1).symm.trans h.2)
      simp [u,h]
    _ ≤ ∑ σ : ι → Bool, ∏ i, u i (σ i) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => nn _ _
    _ = _ := by
      rw [← Fintype.prod_sum u]
      have e : Finset.univ.filter (· ∈ Z) = Z := by ext; simp
      conv_rhs => rw [← e,Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ Z <;> simp [u,prob,h]

theorem bit_entropy {t : ι → ℝ} {s : Finset (ι → Bool)} {Z : Finset ι}
    {q : (ι → Bool) → ℝ} {cost : ι → ℝ}
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) (hz : ∀ σ ∈ s, ∀ i ∈ Z, σ i = false)
    (hw : ∀ i ∈ Z, 1-t i = exp (-cost i))
    (hq : ∀ σ ∈ s, 0 < q σ) (hf : ∀ σ ∈ s, 0 < bitLaw t σ) (hs : ∑ σ ∈ s, q σ = 1) :
    -(∑ σ ∈ s, q σ * log (q σ)) + ∑ σ ∈ s, q σ * log (bitLaw t σ) ≤ -∑ i ∈ Z, cost i := by
  apply entropy_sum hq hf hs
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact (forced_bits ht hz).trans_eq (Finset.prod_congr rfl hw)

end Bits

lemma wall_log (l : List ℝ) (h : ∀ z ∈ l, z < 1) :
    (l.map wallWeight).prod = Real.exp (-(l.map (fun z => (wall z).toReal)).sum) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have lt := h _ List.mem_cons_self
    have fin : wall z ≠ ⊤ := by unfold wall; split_ifs <;> simp_all
    rw [List.map_cons,List.prod_cons,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.map_cons,List.sum_cons,neg_add,Real.exp_add,wallWeight,ite_eq_right fin]

end Orient.Rec
