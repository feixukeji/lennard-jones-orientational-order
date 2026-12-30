import Orient.Design.Basic

/-! The enumerative code of §4.2. A rank counts only smaller signatures;
no finiteness hypothesis on the whole alphabet is needed for decoding. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Concrete.Code

private lemma unary {n m : ℕ} {s t : List Bool}
    (h : List.replicate n true ++ false :: s <+: List.replicate m true ++ false :: t) :
    n = m ∧ s <+: t := by
  obtain ⟨u,h⟩ := h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,u,(List.cons.inj h).2⟩
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

def binary (i : ℕ) := (Nat.digits 2 i).map (· == 1)

lemma binary_inj : Function.Injective binary := by
  let undo := fun b : Bool => if b then 1 else (0:ℕ)
  have rev (i) : (binary i).map undo = Nat.digits 2 i := by
    rw [binary,List.map_map]
    refine ((List.map_inj_left (g := id)).mpr fun d hd => ?_).trans (List.map_id _)
    have := Nat.digits_lt_base (by decide : 1 < 2) hd
    interval_cases d <;> rfl
  intro i j e
  have h := congrArg (List.map undo) e
  rw [rev,rev] at h
  exact (Nat.ofDigits_digits 2 i).symm.trans ((congrArg (Nat.ofDigits (2:ℕ)) h).trans
    (Nat.ofDigits_digits 2 j))

def frameBits (n i : ℕ) :=
  List.replicate n true ++ [false] ++ List.replicate (binary i).length true ++ [false] ++ binary i

lemma frameBits_decode {n m i j : ℕ} (h : frameBits n i <+: frameBits m j) :
    n = m ∧ i = j := by
  simp only [frameBits,List.append_assoc,List.cons_append,List.nil_append] at h
  obtain ⟨hn,h⟩ := unary h
  obtain ⟨hl,h⟩ := unary h
  exact ⟨hn,binary_inj (h.eq_of_length hl)⟩

lemma frameBits_length {n i k : ℕ} (h : i < 2^k) :
    (frameBits n i).length ≤ n+2*k+2 := by
  have l : (binary i).length ≤ k := by
    simp only [binary,List.length_map]
    by_cases h0 : i = 0
    · simp [h0]
    rw [Nat.length_digits _ _ (by decide) h0]
    exact Nat.lt_of_not_ge fun he =>
      h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (Nat.pow_log_le_self _ h0))
  simp only [frameBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

def before (P : ℕ → Prop) (m : ℕ) := (Finset.range m).filter P

lemma rank_lt {P : ℕ → Prop} {m n : ℕ} (hm : P m) (h : m < n) :
    (before P m).card < (before P n).card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono h.le),fun e => ?_⟩
  have hh := e (show m ∈ before P n from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hm⟩)
  exact (lt_irrefl m) (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud}

def alphabet (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (n m : ℕ) :=
  ∃ Y, r.admissible j p Y ∧ cost r γ j p Y = n ∧ signature r γ j p Y = m

lemma word_frame (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :
    word r γ j p X = frameBits (cost r γ j p X)
      (before (alphabet r γ j p (cost r γ j p X)) (signature r γ j p X)).card := rfl

lemma word_decode (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (h : word r γ j p X <+: word r γ j p Y) :
    word r γ j p X = word r γ j p Y ∧ cost r γ j p X = cost r γ j p Y ∧
      signature r γ j p X = signature r γ j p Y := by
  rw [word_frame,word_frame] at h ⊢
  obtain ⟨hc,he⟩ := frameBits_decode h
  refine ⟨by rw [he,hc],hc,?_⟩
  rw [hc] at he
  let P := alphabet r γ j p (cost r γ j p Y)
  have x : P (signature r γ j p X) := ⟨X,hx,hc,rfl⟩
  have y : P (signature r γ j p Y) := ⟨Y,hy,rfl,rfl⟩
  exact le_antisymm (le_of_not_gt fun lt => (rank_lt y lt).ne he.symm)
    (le_of_not_gt fun lt => (rank_lt x lt).ne he)

lemma word_length (hx : r.admissible j p X) {k : ℕ} {T : Finset ℕ}
    (hT : ∀ m, alphabet r γ j p (cost r γ j p X) m → m ∈ T)
    (h : T.card ≤ 2^k) : (word r γ j p X).length ≤ cost r γ j p X + 2*k+2 := by
  rw [word_frame]
  apply frameBits_length
  refine lt_of_lt_of_le (Finset.card_lt_card ⟨?_,?_⟩) h
  · exact fun i hi => hT i (Finset.mem_filter.mp hi).2
  · intro e
    have hh := e (hT _ ⟨X,hx,rfl,rfl⟩)
    exact (lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)

lemma tree_decode (h : signature r γ j p X = signature r γ j p Y)
    (i : ℕ) (hi : i ≤ Nat.clog 2 (r.a.M j)) :
    (fixed r j p X).image (Record.cellIndex p (2^i)) =
      (fixed r j p Y).image (Record.cellIndex p (2^i)) := by
  have e := congrArg Prod.fst (Encodable.encode_injective h)
  let F := fun Z l => (l,(fixed r j p Z).image (Record.cellIndex p (2^l)))
  let I := Finset.range (Nat.clog 2 (r.a.M j)+1)
  change I.image (F X) = I.image (F Y) at e
  have m := Finset.mem_image_of_mem (F X) (show i ∈ I from Finset.mem_range.mpr (by omega))
  rw [e] at m
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp m
  have : l = i := congrArg Prod.fst hl
  subst l
  exact congrArg Prod.snd hl.symm

end Orient.Concrete.Code
