import Order.MixedExp

/-! A positive leading term in the derivative of a weighted exponential.
All weights of the other terms can be summed at their original vertices. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin

variable {k : ℕ} {s : Set (Args k)} {x : Args k} {l : List (Op k)}

lemma sign_le {a d : ℝ} (h : |d| = 1) : d*a ≤ |a| :=
  (le_abs_self _).trans_eq (by rw [abs_mul,h,one_mul])

lemma signs {a b : ℝ} (h : ∀ d : ℝ, |d| = 1 → d*a ≤ b) : |a| ≤ b :=
  abs_le.mpr ⟨by linarith [h (-1) (by norm_num)],by simpa using h 1 abs_one⟩

private lemma signed_leading {σ f v b E C W T D y : ℝ} (hsig : |σ| = 1)
    (hf : 0 ≤ f) (hb : b ∈ Icc (0:ℝ) E) (hc : 1 ≤ C) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (weight : |f| * E ≤ W) (top : σ*v ≤ T+D) (err : |y-b*v| ≤ C*E*T) :
    σ*(f*y) ≤ (C+1)*W*(T+D) := by
  have en := hb.1.trans hb.2
  rw [abs_of_nonneg hf] at weight
  have wn := (mul_nonneg hf en).trans weight
  have a : σ*(y-b*v) ≤ C*E*T := (sign_le hsig).trans err
  have t := (mul_le_mul_of_nonneg_left top hb.1).trans
    (mul_le_mul_of_nonneg_right hb.2 (add_nonneg ht hd))
  calc
    _ = f * (σ*(y-b*v)+b*(σ*v)) := by ring
    _ ≤ f * (C*E*(T+D)+E*(T+D)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (a.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (by positivity))) t) hf
    _ = (C+1)*(f*E)*(T+D) := by ring
    _ ≤ _ := by gcongr

private lemma short_weight {W U T C E D y v b : ℝ} (hc : 1 ≤ C) (_ht : 0 ≤ T)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (hb : b ∈ Icc (0:ℝ) E)
    (weight : U * E ≤ W) (low : |v| ≤ D)
    (err : |y-b*v| ≤ C*E*D) (glue : D ≤ T) : U * |y| ≤ (C+1)*W*T := by
  have en := hb.1.trans hb.2
  have wn := (mul_nonneg hu en).trans weight
  have e : |b*v| ≤ E*D := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_mul hb.2 low (abs_nonneg _) en
  calc
    U * |y| ≤ U * (|y-b*v| + |b*v|) := mul_le_mul_of_nonneg_left
      (by simpa using abs_add_le (y-b*v) (b*v)) hu
    _ ≤ U*(C*E*D+E*D) := mul_le_mul_of_nonneg_left (add_le_add err e) hu
    _ = (C+1)*(U*E)*D := by ring
    _ ≤ _ := by gcongr

def productEstimate (P : ℝ) :=
    ∀ {k : ℕ} {s : Set (Args k)} {x : Args k}, IsOpen s → x ∈ s →
    ∀ (l : List (Op k)), 1 ≤ l.length → l.length ≤ 7 →
    ∀ (T : List (Op k) → ℝ), (∀ a, a.Sublist l → 0 ≤ T a) →
      (∀ a b c, a.Sublist l → b.Sublist l → c.Sublist l → a ≠ [] → b ≠ [] →
        c.Perm (a ++ b) → T a * T b ≤ T c) →
    ∀ (f u : SectorFn k), SmoothOn 7 s f → SmoothOn 7 s u →
    ∀ W D σ : ℝ, 0 ≤ W → 0 ≤ D → |σ| = 1 → 0 ≤ f x Finset.univ →
      (∀ a : List (Op k), a.Sublist l → ∀ B, mixed a f x B ≠ 0 →
        (a ≠ [] → 1 ≤ T a) ∧ ∀ A, |mixed a f x B| * Real.exp (u x A) ≤ W) →
      (∀ a, a.Sublist l → 1 ≤ a.length → a.length < l.length →
        ∀ A, |mixed a u x A| ≤ T a) →
      σ * mixed l u x Finset.univ ≤ T l + D →
        σ * mixed l (fun y A => f y A * Real.exp (u y A)) x Finset.univ ≤ P * W * (T l+D)

theorem weighted_exponential : ∃ P : ℝ, 1 ≤ P ∧ productEstimate P := by
  obtain ⟨C,hc,exp⟩ := mixed_exp
  refine ⟨(2^7+1)*(C+1),one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith),?_⟩
  intro k s x hs hx l pos len T nn glue f u sm su W D σ hw hd sgn hf paid low top
  let full := List.Sublist.refl l
  have tl := nn l full
  obtain ⟨A,_,big⟩ := Finset.exists_max_image Finset.univ (fun A => Real.exp (u x A))
    Finset.univ_nonempty
  let E := Real.exp (u x A)
  have env (B) : Real.exp (u x B) ≤ E := big _ (Finset.mem_univ _)
  have hn : 0 ≤ (C+1)*W*T l := by positivity
  have split (a b : List (Op k)) (sa : a.Sublist l) (sb : b.Sublist l)
      (perm : l.Perm (a++b)) (ne : true = true → a ≠ []) (B H) :
      |mixed a f x B * mixed b (MixedExp.expo u) x H| ≤ (C+1)*W*T l := by
    rw [abs_mul]
    by_cases z : mixed a f x B = 0
    · rw [z,abs_zero,zero_mul]; exact hn
    obtain ⟨fee,w⟩ := paid a sa B z
    have one := fee (ne rfl)
    have eq := perm.length_eq
    rw [List.length_append] at eq
    have pa := List.length_pos_iff.mpr (ne rfl)
    by_cases e : b = []
    · subst b
      have aeq := sa.eq_of_length (by simp at eq; omega)
      subst a
      change |mixed l f x B| * |Real.exp (u x H)| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact (w H).trans ((le_mul_of_one_le_left hw (by linarith : 1 ≤ C+1)).trans
        (le_mul_of_one_le_right (by positivity) one))
    have pb := List.length_pos_iff.mpr e
    obtain ⟨c,bc,err⟩ := exp hs hx b pb (sb.length_le.trans len) T
      (fun _ he => nn _ (he.trans sb))
      (fun a' b' c' i j k => glue _ _ _ (i.trans sb) (j.trans sb) (k.trans sb))
      u su E env (fun a' sub lo lt => low _ (sub.trans sb) lo (by omega)) H
    exact short_weight hc tl (nn _ sb) (abs_nonneg _) bc (w A) (low b sb pb (by omega) H)
      err ((le_mul_of_one_le_left (nn _ sb) one).trans (glue a b l sa sb full (ne rfl) e perm))
  let Y := mixed l (MixedExp.expo u) x Finset.univ
  let Z := mixed l (fun y A => f y A * Real.exp (u y A)) x Finset.univ
  let V := f x Finset.univ
  have estimate : |Z-V*Y| ≤ 2^l.length*((C+1)*W*T l) :=
    MixedExp.product_bound hs hx l true (sm.lower len) ((MixedExp.expo_smooth su).lower len)
      hn split Finset.univ
  obtain ⟨b,hb,err⟩ := exp hs hx l pos len T nn glue u su E env low Finset.univ
  have wv : |V| * E ≤ W := by
    by_cases z : V = 0
    · simpa only [z,abs_zero,zero_mul] using hw
    exact (paid [] (by simp) Finset.univ z).2 A
  have leading : σ*(V*Y) ≤ (C+1)*W*(T l+D) := signed_leading sgn hf hb hc tl hd wv top err
  calc
    σ*Z = σ*(Z-V*Y) + σ*(V*Y) := by ring
    _ ≤ 2^7*((C+1)*W*(T l+D)) + (C+1)*W*(T l+D) := by
      refine add_le_add ((sign_le sgn).trans (estimate.trans ?_)) leading
      gcongr
      · norm_num
      · exact le_add_of_nonneg_right hd
    _ = _ := by ring

end Orient.Evo.Flow
