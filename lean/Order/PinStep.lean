import Order.ImageWeights
import Order.TwoPins

/-! First operations on the difference of two connected coefficients.
Changing the interaction of a pair leaves a forest with two pins. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Orient.Thin.Cluster
variable {ι κ α : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype α]
  [Nonempty α] {k : ℕ} {x : Args k} {A : Finset (Fin k)} {q : Step k}
  {S : ι → Set κ} {d : Fin k → ℝ} {F : ι → Family κ α k}
  {b c P ε : ℝ} {g K : ι → ι → ℝ} {H : Finset ι → ℝ} {t : ι × ι → ℝ}

omit [Nonempty α] in
private lemma change_step (H H' : Finset ι → ℝ) (a : ι) (hb : 0 < b)
    (hd : 0 < d q.1.1) (hf : ∀ i, Control (S i) d x A [q] (F i) b)
    (h : ∀ (G : ι → (κ → α) → ℝ) (r : ι → ℝ), (∀ i, Reads (S i) (G i)) →
      (∀ i, 0 < r i) → (∀ i u, |G i u| ≤ r i) →
      |rooted (moment H' G) a (univ.erase a) - rooted (moment H G) a (univ.erase a)| ≤
        (∏ i, r i) * c) :
    |endpoints q (tensor H' a F) x A - endpoints q (tensor H a F) x A| ≤
      Fintype.card ι * (b^Fintype.card ι * d q.1.1 * c) := by
  let J := fun (T : Finset ι) i u =>
    if i ∈ T then F i u (x+shift q) A else F i u x (omitAt q A)
  let R := fun W T => rooted (moment W (J T)) a (univ.erase a)
  let V := fun T => R H' T - R H T
  have step (T : Finset ι) (i : ι) (hi : i ∉ T) :
      |(V (insert i T) - V T) / divisor q| ≤ b^Fintype.card ι * d q.1.1 * c := by
    let U := update (J T) i (fun u => endpoints q (F i u) x A)
    let r := update (fun _ : ι => b) i (b * d q.1.1)
    have e (W : Finset ι → ℝ) : rooted (moment W U) a (univ.erase a) =
        (R W (insert i T) - R W T) / divisor q := by
      have hc := change_moment (i := i) (F := J (insert i T)) (G := J T) (U := U)
        (t := divisor q) W (by intro j hj; simp [U,J,hj])
        (by intro u; simp [U,J,hi,endpoints])
      exact hc.root (mem_univ _) (mem_univ _)
    have hr (j) : 0 < r j := by
      by_cases hj : j = i
      · subst j; simpa [r] using mul_pos hb hd
      simp [r,hj,hb]
    have hc (j) : Reads (S j) (U j) ∧ ∀ u, |U j u| ≤ r j := by
      by_cases hj : j = i
      · subst j
        have he := (hf i).2.2
        rw [show charge d q [] = d q.1.1 by simp [charge,touched]] at he
        simp only [U,r,update_self]
        exact he
      simp only [U,r,update_of_ne hj]
      by_cases hj' : j ∈ T
      · simp only [J,ite_eq_left hj']; exact (hf j).1
      simp only [J,ite_eq_right hj']; exact (hf j).2.1
    have hp : (∏ j, r j) = b^Fintype.card ι * d q.1.1 := by
      rw [← mul_prod_erase _ r (mem_univ i)]
      have eh : (∏ j ∈ univ.erase i, r j) = ∏ _j ∈ univ.erase i, b :=
        prod_congr rfl fun j hj => update_of_ne (mem_erase.mp hj).1 _ _
      rw [eh,prod_const,← card_univ,← card_erase_add_one (mem_univ i),pow_succ]
      unfold r
      rw [update_self]; ring
    have hh := h U r (fun j => (hc j).1) hr (fun j => (hc j).2)
    rw [e,e,hp,← sub_div,sub_sub_sub_comm] at hh
    exact hh
  have ht (T : Finset ι) : |(V T - V ∅) / divisor q| ≤
      T.card * (b^Fintype.card ι * d q.1.1 * c) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        show V (insert i T) - V ∅ = (V (insert i T)-V T)+(V T-V ∅) by ring,add_div]
      exact (abs_add_le _ _).trans (by linarith [step T i hi])
  have ht' := ht univ
  simp only [V,R,J,mem_univ,notMem_empty,ite_true,ite_false,card_univ] at ht'
  rw [endpoints,endpoints,← sub_div,sub_sub_sub_comm]
  exact ht'

def pinSum (K : ι → ι → ℝ) :=
  ∑ e : ι × ι, forestSum K {e.1,e.2} (univ \ {e.1,e.2})

lemma pinSum_nonneg (hK : ∀ i j, 0 ≤ K i j) : 0 ≤ pinSum K :=
  sum_nonneg fun _ _ => forest_nonneg hK _ _

lemma scaled_cost (hP : 1 ≤ P) (hb : 0 < b) (hc : 0 ≤ c)
    (hK : ∀ i j, 0 ≤ K i j) (U V : Finset ι) :
    b^Fintype.card ι * (c^Fintype.card ι * forestSum (fun i j => P*K i j) U V) ≤
      (b*c*P)^Fintype.card ι * forestSum K U V := by
  rw [forest_scale,mul_pow,mul_pow,← mul_assoc,← mul_assoc]
  have hh := pow_le_pow_right₀ hP (card_le_univ V)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (forest_nonneg hK _ _)

theorem pin_step (hs : Stable univ H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hP : 1 ≤ P) (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ e, |t e - 1| ≤ ε)
    (hl : ∀ E i j, i ≠ j → Link (S i) (S j) (modifyLink t E g i j) (P*K i j))
    (hb : 0 < b) (hd : 0 < d q.1.1) (hf : ∀ i, Control (S i) d x A [q] (F i) b)
    (a : ι) :
    |endpoints q (tensor (discount t univ H) a F) x A - endpoints q (tensor H a F) x A| ≤
      (Fintype.card ι * (b*c*P)^Fintype.card ι * ε) * (pinSum K * d q.1.1) := by
  let V := fun E => endpoints q (tensor (discount t E H) a F) x A
  let W := fun e : ι × ι => forestSum K {e.1,e.2} (univ \ {e.1,e.2})
  let n := Fintype.card ι
  let r := (n:ℝ) * (b*c*P)^n * ε * d q.1.1
  have hc := hs.nonneg
  have hp := zero_lt_one.trans_le hP
  have step (E : Finset (ι × ι)) (e : ι × ι) (hne : e ∉ E) :
      |V (insert e E) - V E| ≤ r * W e := by
    let D := ({e.1,e.2} : Finset ι)
    let K' := fun i j => P*K i j
    have hK' (i j) : 0 ≤ K' i j := mul_nonneg hp.le (hK i j)
    refine (change_step _ _ a hb hd hf (c := |t e - 1| * (c^n * forestSum K' D (univ \ D))) ?_).trans ?_
    · intro G u g₁ g₂ g₃
      rw [discount_insert hne,mul_left_comm]
      exact two_pin_change (discount_stable hs ht E) hK' (hl E) G u g₁ g₂ g₃ a e.1 e.2 (t e)
    have m := mul_le_mul (he e) (scaled_cost hP hb hc hK D (univ \ D))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (forest_nonneg hK' _ _)))
      ((abs_nonneg _).trans (he e))
    convert mul_le_mul_of_nonneg_left m (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le) using 1 <;>
      simp only [r,W,D,K',n] <;> ring
  have bound (E : Finset (ι × ι)) : |V E - V ∅| ≤ r * ∑ e ∈ E, W e := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert e E h ih =>
      rw [sum_insert h,mul_add]
      exact (abs_sub_le _ (V E) _).trans (add_le_add (step E e h) ih)
  have eq : V ∅ = endpoints q (tensor H a F) x A := by
    unfold V; rw [show discount t ∅ H = H by funext U; simp [discount]]
  have g := bound univ
  rw [eq] at g
  exact g.trans_eq (by unfold r n pinSum W; ring)

private lemma endpoint_product {f g h : SectorFn k} {r s t u v : ℝ}
    (h₀ : |f (x+shift q) A| ≤ 1)
    (h₁ : |f (x+shift q) A - 1| ≤ r) (h₂ : |endpoints q f x A| ≤ s)
    (h₃ : |endpoints q h x A - endpoints q g x A| ≤ t)
    (h₄ : |endpoints q g x A| ≤ u) (h₅ : |h x (omitAt q A)| ≤ v) :
    |endpoints q (fun z B => f z B * h z B) x A - endpoints q g x A| ≤ t + r*u + s*v := by
  have e : endpoints q (fun z B => f z B * h z B) x A - endpoints q g x A =
      f (x+shift q) A * (endpoints q h x A - endpoints q g x A) +
      (f (x+shift q) A - 1)*endpoints q g x A + endpoints q f x A*h x (omitAt q A) := by
    unfold endpoints; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h₀).trans h₃
  · rw [abs_mul]; exact mul_le_mul h₁ h₄ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [abs_mul]; exact mul_le_mul h₂ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₂)

theorem image_step (hs : Stable univ H g c) (hK : ∀ i j, 0 ≤ K i j)
    (hP : 1 ≤ P) (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ e, |t e - 1| ≤ ε)
    (hl : ∀ E i j, i ≠ j → Link (S i) (S j) (modifyLink t E g i j) (P*K i j))
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hf : ∀ i, Control (S i) d x A [q] (F i) b)
    (a : ι) (f : SectorFn k) (h₀ : |f (x+shift q) A| ≤ 1)
    (h₁ : |f (x+shift q) A - 1| ≤ Fintype.card ι * k * ε)
    (h₂ : |endpoints q f x A| ≤ Fintype.card ι * ε) :
    let n := Fintype.card ι
    let W := forestSum K {a} (univ.erase a)
    |endpoints q (fun z B => f z B * tensor (discount t univ H) a F z B) x A -
      endpoints q (tensor H a F) x A| ≤
      n * (b*c*P)^n * ε *
        (pinSum K * d q.1.1 + n * k * (W * d q.1.1) + W) := by
  intro n W
  have hp := zero_lt_one.trans_le hP
  let K' := fun i j => P*K i j
  have hK' (i j) : 0 ≤ K' i j := mul_nonneg hp.le (hK i j)
  have h (E : Finset (ι × ι)) :
      TensorBound S (discount t E H) a (c^n * forestSum K' {a} (univ.erase a)) α := by
    intro G r r₁ r₂ r₃
    have hh := weighted_bound (discount_stable hs ht E) hK'
      (fun i _ j _ => hl E i j) r₁ r₂ r₃ (mem_univ a)
    rw [card_univ] at hh
    exact hh
  have raw := h ∅
  rw [show discount t ∅ H = H by funext B; simp [discount]] at raw
  have gu : |endpoints q (tensor H a F) x A| ≤ n * ((b*c*P)^n * W) * d q.1.1 := by
    have g₀ := tensor_bound raw hd (b := fun _ => b) (fun _ => hb) hf
    simp only [prod_const,card_univ,List.length_cons,List.length_nil,zero_add,pow_one,
      payment,touched,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,prod_singleton] at g₀
    exact g₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scaled_cost hP hb hs.nonneg hK _ _) (Nat.cast_nonneg _))
      (hd _).le)
  have gv : |tensor (discount t univ H) a F x (omitAt q A)| ≤ (b*c*P)^n * W := by
    have g₀ := h univ (fun i u => F i u x (omitAt q A)) (fun _ => b)
      (fun i => (hf i).2.1.1) (fun _ => hb) (fun i => (hf i).2.1.2)
    rw [prod_const,card_univ] at g₀
    exact g₀.trans (scaled_cost hP hb hs.nonneg hK _ _)
  refine (endpoint_product h₀ h₁ h₂ (pin_step hs hK hP ht he hl hb (hd _) hf a) gu gv).trans_eq ?_
  unfold n; ring

end Orient.Thin.Cluster
