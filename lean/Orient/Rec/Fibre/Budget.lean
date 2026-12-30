import Orient.Rec.Fibre.Local

/-! The size class of a signature is attained at a law on the very same
piece. Conversely every further conditioning supplies a candidate budget. -/
noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def bill (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) (b : Record) (Q : Measure b.Space) :=
  (1+Real.log (1/γ))*(1+b.occupied p (r.a.M j))+
    b.W (failed p (r.spacing j) (r.a.tol j) X)+
    deviation p (r.spacing j) r.a.analytic (b.placed p (∫ x, x ∂Q))

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud} {B : Book} {n m : ℕ}

lemma word_of_signature (e : signature r γ j p X = signature r γ j p Y) :
    word r γ j p X = word r γ j p Y := by
  rw [word_frame,word_frame,Code.cost,Code.cost,e]

lemma budget_iff (eq : B.encode = encode r) :
    n ∈ budgets r γ j p m ↔ ∃ X, r.admissible j p X ∧ signature r γ j p X = m ∧
      ∃ Q, OnPiece B r γ j p (encode r γ j p X) Q ∧
        n = ⌈bill r γ j p X (encode r γ j p X) Q⌉₊ := by
  constructor
  · rintro ⟨X,hx,e,Q,i,a,u,t⟩
    refine ⟨X,hx,e,Q,⟨i,a,?_⟩,t⟩
    filter_upwards [u] with z hz
    obtain ⟨Y,hy,ey,f⟩ := hz
    refine ⟨Y,hy,?_⟩
    rw [eq,encode,word_of_signature (ey.trans e.symm),f]
    rfl
  rintro ⟨X,hx,e,Q,⟨i,a,u⟩,t⟩
  refine ⟨X,hx,e,Q,i,a,?_,t⟩
  filter_upwards [u] with z hz
  obtain ⟨Y,hy,f⟩ := hz
  rw [eq] at f
  have w : word r γ j p Y = word r γ j p X := congrArg Record.word f
  exact ⟨Y,hy,(word_decode hy hx ⟨[],by rw [List.append_nil,w]⟩).2.2.trans e,
    congrArg (fun b : Record => {b with word := []}) f⟩

lemma bill_candidate (eq : B.encode = encode r) (hx : r.admissible j p X)
    {Q} (hQ : OnPiece B r γ j p (encode r γ j p X) Q) :
    Code.cost r γ j p X ≤ ⌈bill r γ j p X (encode r γ j p X) Q⌉₊ :=
  Nat.sInf_le ((budget_iff eq).mpr ⟨X,hx,rfl,Q,hQ,rfl⟩)

lemma attained (eq : B.encode = encode r) (h : alphabet r γ j p n m) :
    ∃ X, r.admissible j p X ∧ signature r γ j p X = m ∧
      ∃ Q, OnPiece B r γ j p (encode r γ j p X) Q ∧ bill r γ j p X (encode r γ j p X) Q ≤ n := by
  obtain ⟨X,hx,rfl,rfl⟩ := h
  let b := encode r γ j p X
  have t : OnPiece B r γ j p b (Measure.dirac b.lift) := by
    refine ⟨inferInstance,integrable_dirac (by simp),?_⟩
    rw [ae_dirac_eq]
    exact ⟨X,hx,by rw [eq]⟩
  have ne : (budgets r γ j p (signature r γ j p X)).Nonempty :=
    ⟨_,(budget_iff eq).mpr ⟨X,hx,rfl,_,t,rfl⟩⟩
  obtain ⟨Y,hy,e,Q,a,u⟩ := (budget_iff eq).mp (Nat.sInf_mem ne)
  exact ⟨Y,hy,e,Q,a,(Nat.le_ceil _).trans_eq (congrArg Nat.cast u.symm)⟩

lemma bill_pos (g : 0 < γ) (u : γ < 1) (r : Run) (j : ℕ) (p : Period) (X : Cloud)
    (b : Record) (Q : Measure b.Space) : 1 ≤ bill r γ j p X b Q := by
  have d : 0 ≤ b.W (failed p (r.spacing j) (r.a.tol j) X) :=
    le_trans (by positivity) (b.W_lower _)
  have e : 0 ≤ deviation p (r.spacing j) r.a.analytic (b.placed p (∫ x, x ∂Q)) :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  have l := Real.log_nonneg ((one_le_div g).mpr u.le)
  have k := Nat.cast_nonneg (α := ℝ) (b.occupied p (r.a.M j))
  unfold bill
  linarith [mul_nonneg l k]

/-- The purely counting estimate required by the enumerative prefix.
It suffices to bound arbitrary finite sets of different signatures. -/
def AlphabetBound (r : Run) (j : ℕ) :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p n, ∀ T : Finset ℕ,
    (∀ m ∈ T, alphabet r γ j p n m) →
    (T.card : ℝ) ≤ 2^⌊r.a.geometryBound/16*n⌋₊

def Length (r : Run) (j : ℕ) (B : Book) :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p X, r.admissible j p X →
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q → b.word.length ≤ r.a.geometryBound * bill r γ j p X b Q

theorem length_of_alphabet (eq : B.encode = encode r) (hg : 8 ≤ r.a.geometryBound)
    (h : AlphabetBound r j) : Length r j B := by
  intro γ g u p X hx
  rw [eq]
  intro b Q hQ
  let n := Code.cost r γ j p X
  let m := signature r γ j p X
  let G := r.a.geometryBound
  let k := ⌊G/16*n⌋₊
  let P := alphabet r γ j p n
  let t := bill r γ j p X (encode r γ j p X) Q
  have pos : 1 ≤ t := bill_pos g u _ _ _ _ _ _
  have v : (n:ℝ) ≤ 2*t := by
    have e := Nat.cast_le (α := ℝ) |>.mpr (bill_candidate eq hx hQ)
    change _ ≤ (⌈t⌉₊:ℝ) at e
    exact e.trans (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)])
  have ub : ((before P (m+1)).card:ℝ) ≤ 2^k :=
    h _ g u _ n _ fun _ hm => (Finset.mem_filter.mp hm).2
  have lt : (before P m).card < 2^k :=
    (rank_lt (P := P) ⟨X,hx,rfl,rfl⟩ (Nat.lt_succ_self m)).trans_le (by exact_mod_cast ub)
  have count : ((word r γ j p X).length:ℝ) ≤ (n:ℝ)+2*k+2 := by
    rw [word_frame]
    exact_mod_cast (show (frameBits n _).length ≤ _ from frameBits_length lt)
  have gp : 0 ≤ G := by unfold G; linarith
  have e : (k:ℝ) ≤ G/16*n := Nat.floor_le (by positivity)
  exact count.trans (show _ ≤ G*t by
    change 8 ≤ G at hg
    linarith [mul_le_mul_of_nonneg_left v gp,mul_le_mul_of_nonneg_right hg (show 0 ≤ t by linarith)])

end Orient.Rec.Fibre
