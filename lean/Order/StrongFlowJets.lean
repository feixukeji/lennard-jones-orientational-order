import Order.StrongFlowSolution
import Order.SectorPartialsNorm

/-! A function on a sector and its time derivative, differentiated along
the same coordinate lines. At each level both functions have a common
bound, independent of the sector dimension. -/
noncomputable section
open LJ Set Filter Topology
namespace Orient.Evo.StrongFlow
open Concrete SectorPartials

abbrev Family (k : ℕ) := ℝ → Sector k → ℝ

variable {k n : ℕ} {s : Set (Sector k)} {M N : ℝ} {a : Axis k}
  {F G H J P Q : Family k}

def Level (s : Set (Sector k)) (M : ℝ) (F G : Family k) :=
  ∀ t ∈ time, ∀ x ∈ s, HasDerivWithinAt (fun u => F u x) (G t x) time t ∧
    |F t x| ≤ M ∧ |G t x| ≤ M

def Along (s : Set (Sector k)) (a : Axis k) (F P : Family k) :=
  ∀ t ∈ time, ∀ x ∈ s, HasDerivAt (F t ∘ line x a.1 a.2) (P t x) 0

def Track (s : Set (Sector k)) (M : ℝ) : ℕ → Family k → Family k → Prop
  | 0, F, G => Level s M F G
  | n+1, F, G => Level s M F G ∧ ∀ a : Axis k, ∃ P Q,
      Along s a F P ∧ Along s a G Q ∧ Track s M n P Q

lemma Along.congr (h : Along s a F P) (hs : IsOpen s)
    (e : ∀ t ∈ time, ∀ x ∈ s, H t x = F t x) : Along s a H P := by
  intro t ht x hx
  apply (h t ht x hx).congr_of_eventuallyEq
  have lim : Tendsto (line x a.1 a.2) (𝓝 0) (𝓝 x) := by
    simpa only [line_zero] using (line_smooth x a.1 a.2).continuous.tendsto 0
  exact (lim.eventually (hs.eventually_mem hx)).mono fun _ hy => e t ht _ hy

lemma Along.add (h : Along s a F P) (g : Along s a H Q) : Along s a (F+H) (P+Q) :=
  fun t ht x hx => (h t ht x hx).add (g t ht x hx)

lemma Along.neg (h : Along s a F P) : Along s a (-F) (-P) :=
  fun t ht x hx => (h t ht x hx).neg

lemma Along.mul (h : Along s a F P) (g : Along s a H Q) :
    Along s a (F*H) (P*H + F*Q) := by
  intro t ht x hx
  have d := (h t ht x hx).mul (g t ht x hx)
  rw [Function.comp_apply, Function.comp_apply, line_zero] at d
  exact d

lemma Track.level (h : Track s M n F G) : Level s M F G := by
  cases n with
  | zero => exact h
  | succ => exact h.1

lemma Track.congr (h : Track s M n F G) (hs : IsOpen s)
    (e : ∀ t ∈ time, ∀ x ∈ s, H t x = F t x)
    (d : ∀ t ∈ time, ∀ x ∈ s, J t x = G t x) : Track s M n H J := by
  have base : Level s M H J := by
    intro t ht x hx
    obtain ⟨der, hf, hg⟩ := h.level t ht x hx
    rw [d t ht x hx]
    exact ⟨der.congr_of_mem (fun u hu => e u hu x hx) ht,
      by rw [e t ht x hx]; exact hf, hg⟩
  cases n with
  | zero => exact base
  | succ n =>
    refine ⟨base, fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    exact ⟨P, Q, f.congr hs e, g.congr hs d, next⟩

lemma Track.lower (h : Track s M (n+1) F G) : Track s M n F G := by
  induction n generalizing F G with
  | zero => exact h.level
  | succ n ih =>
    refine ⟨h.level, fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    exact ⟨P, Q, f, g, ih next⟩

lemma Track.enlarge (h : Track s M n F G) (le : M ≤ N) : Track s N n F G := by
  induction n generalizing F G with
  | zero =>
    intro t ht x hx
    obtain ⟨d, f, g⟩ := h.level t ht x hx
    exact ⟨d, f.trans le, g.trans le⟩
  | succ n ih =>
    refine ⟨(ih h.lower).level, fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    exact ⟨P, Q, f, g, ih next⟩

lemma Track.neg (h : Track s M n F G) : Track s M n (-F) (-G) := by
  induction n generalizing F G with
  | zero =>
    intro t ht x hx
    obtain ⟨d, f, g⟩ := h.level t ht x hx
    exact ⟨d.neg, by simpa using f, by simpa using g⟩
  | succ n ih =>
    refine ⟨(ih h.lower).level, fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    exact ⟨_, _, f.neg, g.neg, ih next⟩

lemma Track.add (h : Track s M n F G) (u : Track s N n H J) :
    Track s (M+N) n (F+H) (G+J) := by
  induction n generalizing F G H J with
  | zero =>
    intro t ht x hx
    obtain ⟨d, f, g⟩ := h.level t ht x hx
    obtain ⟨e, v, w⟩ := u.level t ht x hx
    exact ⟨d.add e, (abs_add_le _ _).trans (add_le_add f v),
      (abs_add_le _ _).trans (add_le_add g w)⟩
  | succ n ih =>
    refine ⟨(ih h.lower u.lower).level, fun a => ?_⟩
    obtain ⟨_, _, f, g, next⟩ := h.2 a
    obtain ⟨_, _, v, w, step⟩ := u.2 a
    exact ⟨_, _, f.add v, g.add w, ih next step⟩

lemma Track.sub (h : Track s M n F G) (u : Track s N n H J) :
    Track s (M+N) n (F-H) (G-J) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add u.neg

def productBound (n : ℕ) (M N : ℝ) : ℝ := 2^(n+1)*(M*N)

private lemma product_level (h : Level s M F G) (u : Level s N H J) (n : ℕ) :
    Level s (productBound n M N) (F*H) (G*H+F*J) := by
  intro t ht x hx
  obtain ⟨d, f, g⟩ := h t ht x hx
  obtain ⟨e, v, w⟩ := u t ht x hx
  have m := (abs_nonneg _).trans f
  have l := (abs_nonneg _).trans v
  have le : 2*(M*N) ≤ productBound n M N :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by simp)) (mul_nonneg m l)
  have prod {x y : ℝ} (a : |x| ≤ M) (b : |y| ≤ N) : |x*y| ≤ M*N :=
    (abs_mul _ _).trans_le (mul_le_mul a b (abs_nonneg _) m)
  refine ⟨d.mul e, (prod f v).trans ((le_mul_of_one_le_left (mul_nonneg m l)
    (by norm_num : (1:ℝ) ≤ 2)).trans le), ?_⟩
  rw [two_mul] at le
  exact (abs_add_le _ _).trans ((add_le_add (prod g v) (prod f w)).trans le)

lemma Track.mul (h : Track s M n F G) (u : Track s N n H J) :
    Track s (productBound n M N) n (F*H) (G*H+F*J) := by
  induction n generalizing F G H J with
  | zero => exact product_level h.level u.level 0
  | succ n ih =>
    refine ⟨product_level h.level u.level _, fun a => ?_⟩
    obtain ⟨P, Q, f, g, next⟩ := h.2 a
    obtain ⟨R, S, v, w, step⟩ := u.2 a
    refine ⟨_, _, f.mul v, (g.mul v).add (f.mul w), ?_⟩
    rw [show Q*H + G*R + (P*J + F*S) = Q*H + P*J + (G*R + F*S) by abel,
      show productBound (n+1) M N = productBound n M N + productBound n M N by
        unfold productBound; rw [pow_succ _ (n+1)]; ring]
    exact (ih next u.lower).add (ih h.lower step)

end Orient.Evo.StrongFlow
