import Orient.Thin.Mixed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Order.MixedExpInterpolation

/-! Chain rule with a positive highest-order coefficient for a mixture
of spatial derivatives and deletion differences. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Thin

namespace MixedExp

-- At most six outer operations branch in the product rule.
def price : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^6 * (price n + 1)

lemma price_one (n : ℕ) : 1 ≤ price n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [price]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)

private lemma recover {a b c R E P : ℝ} (hb : b ∈ Icc (0:ℝ) E)
    (hc : |c| ≤ R) (h : |a-b*c| ≤ P * E * R) :
    |a| ≤ (P+1) * E * R := by
  have d : |b*c| ≤ E*R := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_mul hb.2 hc (abs_nonneg _) (hb.1.trans hb.2)
  calc
    |a| ≤ |a-b*c| + |b*c| := by simpa using abs_add_le (a-b*c) (b*c)
    _ ≤ P * E * R + E*R := add_le_add h d
    _ = _ := by ring

variable {k : ℕ} {s : Set (Args k)} {x : Args k}

private lemma estimate (hs : IsOpen s) (hx : x ∈ s) (T : List (Op k) → ℝ)
    (E : ℝ) (n : ℕ) : ∀ l : List (Op k), 1 ≤ l.length → l.length ≤ 7 → l.length ≤ n →
    (∀ a, a.Sublist l → 0 ≤ T a) →
    (∀ a b c, a.Sublist l → b.Sublist l → c.Sublist l → a ≠ [] → b ≠ [] →
      c.Perm (a ++ b) → T a * T b ≤ T c) →
    ∀ u : SectorFn k, SmoothOn 7 s u → (∀ A, Real.exp (u x A) ≤ E) →
    (∀ a, a.Sublist l → 1 ≤ a.length → a.length < l.length → ∀ A, |mixed a u x A| ≤ T a) →
    ∀ A, ∃ b ∈ Icc (0:ℝ) E,
      |mixed l (expo u) x A - b * mixed l u x A| ≤ price n * E * T l := by
  induction n with
  | zero => intro l lo _ hn; omega
  | succ n ih =>
    intro l lo hi hn nn glue u sm hE proper A
    rcases l.eq_nil_or_concat' with rfl|⟨q,o,rfl⟩
    · simp at lo
    have len : (q++[o]).length = q.length+1 := by simp
    have hq : q.length ≤ 6 := by omega
    have sub : q.Sublist (q++[o]) := (List.prefix_append _ _).sublist
    obtain ⟨v,sv,ev,transfer,eq⟩ := last_step hs hx sm hE hq o A
    have low (a) (ha : a.Sublist q) (pa : 1 ≤ a.length) :
        ∀ B, |mixed a v x B| ≤ T a :=
      transfer a ((ha.trans sub).length_le.trans hi) _
        (proper a (ha.trans sub) pa (by rw [len]; exact Nat.lt_succ_of_le ha.length_le))
    -- Recover the full derivative of exp v only on nonempty sublists of q.
    have lower (a) (ha : a.Sublist q) (pa : 1 ≤ a.length) (B) :
        |mixed a (expo v) x B| ≤ (price n+1) * E * T a := by
      have al := ha.trans sub
      obtain ⟨b,hb,err⟩ := ih a pa (al.length_le.trans hi) (ha.length_le.trans (by omega))
        (fun _ h => nn _ (h.trans al))
        (fun _ _ _ ha hb hc => glue _ _ _ (ha.trans al) (hb.trans al) (hc.trans al))
        v sv ev (fun _ h p _ => low _ (h.trans ha) p) B
      exact recover hb (low _ ha pa B) err
    have e0 : 0 ≤ E := (Real.exp_pos _).le.trans (hE A)
    have p0 : 0 ≤ price n := zero_le_one.trans (price_one n)
    have t0 := nn (q++[o]) (List.Sublist.refl _)
    let R := (price n+1) * E * T (q++[o])
    have r0 : 0 ≤ R := by unfold R; positivity
    refine ⟨expo v x A,⟨(Real.exp_pos _).le,ev A⟩,?_⟩
    rw [eq,append q [o] u]
    refine (product_bound hs hx q true ((expo_smooth sv).lower (by omega))
      (sm.mixed hs [o] (m := q.length) (by simp; omega)) r0 ?_ A).trans ?_
    · intro a b ha hb perm hit B D
      have ne := hit rfl
      have pa : 1 ≤ a.length := Nat.pos_of_ne_zero (fun e => ne (List.length_eq_zero_iff.mp e))
      have bl : (b++[o]).Sublist (q++[o]) := hb.append (List.Sublist.refl _)
      have size := perm.length_eq
      rw [List.length_append] at size
      have short : (b++[o]).length < (q++[o]).length := by simp only [List.length_append]; omega
      have bd := proper (b++[o]) bl (by simp) short D
      have wt := glue a (b++[o]) (q++[o]) (ha.trans sub) bl (List.Sublist.refl _) ne
        (by simp) (by rw [← List.append_assoc]; exact perm.append_right _)
      rw [← append,abs_mul]
      refine (mul_le_mul (lower a ha pa B) bd (abs_nonneg _)
        ((abs_nonneg _).trans (lower a ha pa B))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left wt (by positivity)
    calc
      2^q.length * R ≤ 2^6 * R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) r0
      _ = price (n+1) * E * T (q++[o]) := by rw [price]; unfold R; simp only [mul_assoc]

end MixedExp

open MixedExp in
theorem mixed_exp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ} {s : Set (Args k)} {x : Args k},
      IsOpen s → x ∈ s → ∀ (l : List (Op k)), 1 ≤ l.length → l.length ≤ 7 →
      ∀ (T : List (Op k) → ℝ),
      (∀ a, a.Sublist l → 0 ≤ T a) →
      (∀ a b c, a.Sublist l → b.Sublist l → c.Sublist l → a ≠ [] → b ≠ [] →
        c.Perm (a ++ b) → T a * T b ≤ T c) →
      ∀ (u : SectorFn k), SmoothOn 7 s u → ∀ E : ℝ, (∀ A, Real.exp (u x A) ≤ E) →
      (∀ a, a.Sublist l → 1 ≤ a.length → a.length < l.length →
        ∀ A, |mixed a u x A| ≤ T a) →
      ∀ A, ∃ b ∈ Icc (0:ℝ) E,
        |mixed l (fun y B => Real.exp (u y B)) x A - b * mixed l u x A| ≤ C * E * T l := by
  refine ⟨price 7,price_one 7,?_⟩
  intro k s x hs hx l lo hi T nn glue u sm E hE proper A
  exact estimate hs hx T E 7 l lo hi hi nn glue u sm hE proper A

end Orient.Evo
