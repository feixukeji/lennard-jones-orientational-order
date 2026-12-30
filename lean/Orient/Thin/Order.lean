import Orient.Thin.Activity

/-! Two exact properties of shared priorities: an extra rejection only
decreases the probability factor, and distant retained labels drop out. -/
noncomputable section
open LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Thin
variable {η : ℝ} {p : Period} {X Y : Sites} {a : Plane}

def priority (η : ℝ) (p : Period) (X Y : Sites) :=
  reject η p (X.card + Y.card) X Y

lemma priority_bounds (η : ℝ) (p : Period) (X Y : Sites) :
    0 ≤ priority η p X Y ∧ priority η p X Y ≤ 1 := reject_bounds _ _ _ _ _ rfl

lemma priority_eq (η : ℝ) (p : Period) (X Y : Sites) :
    (X.card + (Y.card : ℝ)) * priority η p X Y =
      (∑ x ∈ X, priority η p (X.erase x) Y) +
        ∑ y ∈ Y, (1 - accept η p X y) * priority η p X (Y.erase y) := by
  rcases Nat.eq_zero_or_pos (X.card+Y.card) with h|h
  · have hx : X = ∅ := Finset.card_eq_zero.mp (by omega)
    have hy : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hx,hy]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have he : X.card + (Y.card : ℝ) = k+1 := by exact_mod_cast hk
  rw [he,priority,hk,reject,mul_div_cancel₀ _ (by positivity)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
    (Finset.sum_congr rfl fun y hy => congrArg _ ?_)
  · have e : (X.erase x).card + Y.card = k := by
      rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨_,hx⟩; omega
    rw [priority,e]
  · have e : X.card + (Y.erase y).card = k := by
      rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨_,hy⟩; omega
    rw [priority,e]

lemma priority_extra (η : ℝ) (p : Period) (X : Sites) (ha : a ∉ Y) :
    priority η p X (insert a Y) ≤ priority η p X Y := by
  suffices h : ∀ n : ℕ, ∀ X Y : Sites, X.card + Y.card ≤ n → a ∉ Y →
      priority η p X (insert a Y) ≤ priority η p X Y from h _ X Y le_rfl ha
  intro n
  induction n with
  | zero =>
    intro U V h _
    have hv : V = ∅ := Finset.card_eq_zero.mp (by omega)
    refine (priority_bounds _ _ _ _).2.trans (le_of_eq ?_)
    simp only [hv,priority,Finset.card_empty,add_zero,reject_empty]
  | succ n ih =>
    intro U V h hv
    have h1 := Finset.sum_le_sum (s := U) fun x hx =>
      ih (U.erase x) V (by
        rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨_,hx⟩; omega) hv
    have h2 : (∑ y ∈ V, (1-accept η p U y) * priority η p U ((insert a V).erase y)) ≤
        ∑ y ∈ V, (1-accept η p U y) * priority η p U (V.erase y) := by
      refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_
        (sub_nonneg.mpr (accept_bounds _ _ _ _).2)
      rw [Finset.erase_insert_of_ne (show a ≠ y by rintro rfl; contradiction)]
      exact ih _ _ (by
        rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨_,hy⟩; omega) (by simp [hv])
    have e := priority_eq η p U (insert a V)
    rw [Finset.card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,Finset.sum_insert hv,
      Finset.erase_insert hv] at e
    have e' := priority_eq η p U V
    apply le_of_mul_le_mul_left _ (by positivity : 0 < U.card + ((V.card : ℝ)+1))
    have h3 := mul_nonneg (accept_bounds η p U a).1 (priority_bounds η p U V).1
    linarith

lemma priority_distant (η : ℝ) (p : Period) (ha : a ∉ X)
    (hfar : ∀ y ∈ Y, edge η p y a = 1) :
    priority η p (insert a X) Y = priority η p X Y := by
  suffices h : ∀ n : ℕ, ∀ X Y : Sites, X.card + Y.card ≤ n → a ∉ X →
      (∀ y ∈ Y, edge η p y a = 1) → priority η p (insert a X) Y = priority η p X Y from
    h _ X Y le_rfl ha hfar
  intro n
  induction n with
  | zero =>
    intro U V h _ _
    have hv : V = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hv,priority,reject_empty]
  | succ n ih =>
    intro U V h hu hh
    have h1 : (∑ x ∈ U, priority η p ((insert a U).erase x) V) =
        ∑ x ∈ U, priority η p (U.erase x) V := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.erase_insert_of_ne (show a ≠ x by rintro rfl; contradiction)]
      exact ih _ _ (by rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨_,hx⟩; omega)
        (by simp [hu]) hh
    have h2 : (∑ y ∈ V, (1-accept η p (insert a U) y) * priority η p (insert a U) (V.erase y)) =
        ∑ y ∈ V, (1-accept η p U y) * priority η p U (V.erase y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have e := ih U (V.erase y) (by
        rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨_,hy⟩; omega)
        hu (fun z hz => hh z (Finset.mem_erase.mp hz).2)
      rw [e,accept,Finset.prod_insert hu,hh y hy,one_mul]; rfl
    have e := priority_eq η p (insert a U) V
    rw [Finset.card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one,Finset.sum_insert hu,
      Finset.erase_insert hu,h1,h2] at e
    apply mul_left_cancel₀ (by positivity : U.card + 1 + (V.card : ℝ) ≠ 0)
    linarith [priority_eq η p U V]

end Orient.Thin
