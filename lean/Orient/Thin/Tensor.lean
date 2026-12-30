import Orient.Thin.Linear

/-! Multilinear telescoping on a divided-difference grid. There is a
choice of one particle for each operation. A repeated derivative need
only generate a distance factor the first time its label is encountered. -/
noncomputable section
open Finset Function LJ
open scoped Classical
namespace Orient.Thin.Cluster
variable {ι κ α : Type*} [DecidableEq ι] {k : ℕ}

def upper (q : Step k) (f : SectorFn k) : SectorFn k := fun z B => f (z+shift q) B
def lower (q : Step k) (f : SectorFn k) : SectorFn k := fun z B => f z (omitAt q B)

def charge (d : Fin k → ℝ) (q : Step k) (L : Grid k) :=
  if q.1.1 ∈ touched (L.map Prod.fst) then 1 else d q.1.1

def payment (d : Fin k → ℝ) (L : Grid k) :=
  ∏ i ∈ touched (L.map Prod.fst), d i

lemma payment_cons (d : Fin k → ℝ) (q : Step k) (L : Grid k) :
    payment d (q::L) = charge d q L * payment d L := by
  have he : touched ((q::L).map Prod.fst) = insert q.1.1 (touched (L.map Prod.fst)) := by
    simp [touched]
  rw [payment,he,charge]
  split
  next h => rw [insert_eq_of_mem h,one_mul]; rfl
  next h => rw [prod_insert h]; rfl

abbrev Family (κ α : Type*) (k : ℕ) := (κ → α) → SectorFn k

def Control (s : Set κ) (d : Fin k → ℝ) (x : Args k) (A : Finset (Fin k)) :
    Grid k → Family κ α k → ℝ → Prop
  | [], F, b => Reads s (fun t => F t x A) ∧ ∀ t, |F t x A| ≤ b
  | q::L, F, b =>
    Control s d x A L (fun t => upper q (F t)) b ∧
    Control s d x A L (fun t => lower q (F t)) b ∧
    Control s d x A L (fun t => endpoints q (F t)) (b * charge d q L)

variable [Fintype ι] [Fintype κ] [Fintype α] {a : ι} {H : Finset ι → ℝ}
  {x : Args k} {A : Finset (Fin k)} {d : Fin k → ℝ} {S : ι → Set κ}
  {L : Grid k} {F : ι → Family κ α k} {b : ι → ℝ} {c : ℝ}

def tensor (H : Finset ι → ℝ) (a : ι) (F : ι → Family κ α k) : SectorFn k :=
  fun x A => rooted (moment H (fun i t => F i t x A)) a (univ.erase a)

lemma tensor_split (H : Finset ι → ℝ) (a : ι) (L : Grid k) (q : Step k)
    (F : ι → Family κ α k) (x : Args k) (A : Finset (Fin k)) {R : ℝ}
    (h : ∀ i : ι, ∀ G : ι → Family κ α k,
      (∀ j, G j = (fun t => upper q (F j t)) ∨ G j = (fun t => lower q (F j t))) →
      |delta L (tensor H a (update G i (fun t => endpoints q (F i t)))) x A| ≤ R) :
    |delta (q::L) (tensor H a F) x A| ≤ Fintype.card ι * R := by
  let J := fun (T : Finset ι) i t => if i ∈ T then upper q (F i t) else lower q (F i t)
  let V := fun T => delta L (tensor H a (J T)) x A
  have hstep (T : Finset ι) (i : ι) (hi : i ∉ T) :
      |(V (insert i T) - V T) / divisor q| ≤ R := by
    let U := update (J T) i (fun t => endpoints q (F i t))
    have e : tensor H a U = fun z B =>
        (tensor H a (J (insert i T)) z B - tensor H a (J T) z B) / divisor q := by
      funext z B
      have he := change_moment (i := i) (F := fun j t => J (insert i T) j t z B)
        (G := fun j t => J T j t z B) (U := fun j t => U j t z B) (t := divisor q) H
        (by intro j hj; simp [U,J,hj]) (by
          intro t; simp [U,J,hi,endpoints,lower,upper])
      exact he.root (mem_univ _) (mem_univ a)
    have h1 := h i (J T) (by
      intro j
      by_cases hj : j ∈ T
      · left; simp [J,hj]
      · right; simp [J,hj])
    rw [show update (J T) i _ = U from rfl,e,delta_div,delta_sub] at h1
    exact h1
  have ht (T : Finset ι) : |(V T - V ∅) / divisor q| ≤ T.card * R := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        show V (insert i T) - V ∅ = (V (insert i T)-V T) + (V T-V ∅) by ring,add_div]
      exact (abs_add_le _ _).trans (by linarith [hstep T i hi])
  have e : endpoints q (tensor H a F) = fun z B =>
      (tensor H a (J univ) z B - tensor H a (J ∅) z B) / divisor q := by
    funext z B; simp [endpoints,tensor,J,upper,lower]
  rw [delta,e,delta_div,delta_sub]
  simpa only [card_univ] using ht univ

def TensorBound (S : ι → Set κ) (H : Finset ι → ℝ) (a : ι) (c : ℝ) (α : Type*)
    [Fintype α] :=
  ∀ (F : ι → (κ → α) → ℝ) (b : ι → ℝ), (∀ i, Reads (S i) (F i)) →
    (∀ i, 0 < b i) → (∀ i t, |F i t| ≤ b i) →
      |rooted (moment H F) a (univ.erase a)| ≤ (∏ i, b i) * c

theorem tensor_bound (h : TensorBound S H a c α) (hd : ∀ i, 0 < d i)
    (hb : ∀ i, 0 < b i) (hf : ∀ i, Control (S i) d x A L (F i) (b i)) :
    |delta L (tensor H a F) x A| ≤
      (Fintype.card ι : ℝ)^L.length * ((∏ i, b i) * c) * payment d L := by
  induction L generalizing F b with
  | nil =>
    simp only [payment,touched,List.map_nil,List.toFinset_nil,prod_empty,mul_one,List.length_nil,
      pow_zero,one_mul,delta]
    exact h _ b (fun i => (hf i).1) hb (fun i => (hf i).2)
  | cons q L ih =>
    let t := charge d q L
    have ht : 0 < t := by unfold t charge; split; exact one_pos; apply hd
    rw [payment_cons,List.length_cons,pow_succ']
    have e : (Fintype.card ι : ℝ) * Fintype.card ι ^ L.length * ((∏ i, b i) * c) *
        (charge d q L * payment d L) =
        Fintype.card ι * ((Fintype.card ι : ℝ)^L.length * (((∏ i, b i)*t) * c) * payment d L) := by
      unfold t; ring
    rw [e]
    refine tensor_split _ _ _ _ _ _ _ fun i G hg => ?_
    let b' := update b i (b i*t)
    have hb' (j) : 0 < b' j := by
      by_cases he : j = i
      · subst j; simpa [b'] using mul_pos (hb i) ht
      simp only [b',update_of_ne he]; apply hb
    have he : (∏ j, b' j) = (∏ j, b j) * t := by
      rw [← mul_prod_erase _ b' (mem_univ i),← mul_prod_erase _ b (mem_univ i)]
      have he' : (∏ j ∈ univ.erase i, b' j) = ∏ j ∈ univ.erase i, b j :=
        prod_congr rfl fun j hj => update_of_ne (mem_erase.mp hj).1 _ _
      rw [he']; unfold b'; rw [update_self]; ring
    rw [← he]
    refine ih hb' fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [b',update_self]; exact (hf i).2.2
    simp only [b',update_of_ne hj]
    rcases hg j with e|e
    · rw [e]; exact (hf j).1
    · rw [e]; exact (hf j).2.1

end Orient.Thin.Cluster
