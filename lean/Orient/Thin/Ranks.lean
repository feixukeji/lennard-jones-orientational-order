import Orient.Thin.Convolution

/-! Finite independent ranks. Conditional on no ties the last label is
uniform, and the remaining order is again exchangeable. -/
noncomputable section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Orient.Thin.Cluster
variable {κ α : Type*} [DecidableEq κ] [LinearOrder α] {s : Finset κ}
  {U : Finset (κ → α)} {i j : κ}

def Exchangeable (s : Finset κ) (U : Finset (κ → α)) :=
  (∀ t ∈ U, Function.Injective t) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ U, t ∘ Equiv.swap i j ∈ U

def lastRank (s : Finset κ) (U : Finset (κ → α)) (i : κ) :=
  U.filter fun t => ∀ j ∈ s, t j ≤ t i

omit [DecidableEq κ] in
lemma last_mem {t : κ → α} : t ∈ lastRank s U i ↔ t ∈ U ∧ ∀ j ∈ s, t j ≤ t i :=
  mem_filter

lemma swap_mem {k : κ} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
    Equiv.swap i j k ∈ s := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

namespace Exchangeable
variable (h : Exchangeable s U)
include h

lemma restrict (i : κ) : Exchangeable (s.erase i) (lastRank s U i) := by
  refine ⟨fun t ht => h.1 t (last_mem.mp ht).1,?_⟩
  intro j hj k hk t ht
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hne',hk⟩ := mem_erase.mp hk
  obtain ⟨ht,hl⟩ := last_mem.mp ht
  refine last_mem.mpr ⟨h.2 _ hj _ hk t ht,fun l hl' => ?_⟩
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hne.symm hne'.symm]
  exact hl _ (swap_mem hj hk hl')

lemma last_card (hi : i ∈ s) (hj : j ∈ s) :
    (lastRank s U i).card = (lastRank s U j).card := by
  refine card_bij' (fun t _ => t ∘ Equiv.swap i j) (fun t _ => t ∘ Equiv.swap i j)
    ?_ ?_ (fun _ _ => by ext; simp) (fun _ _ => by ext; simp)
  · intro t ht
    obtain ⟨ht,hl⟩ := last_mem.mp ht
    refine last_mem.mpr ⟨h.2 _ hi _ hj _ ht,fun k hk => ?_⟩
    simpa using hl _ (swap_mem hi hj hk)
  · intro t ht
    obtain ⟨ht,hl⟩ := last_mem.mp ht
    refine last_mem.mpr ⟨h.2 _ hi _ hj _ ht,fun k hk => ?_⟩
    simpa using hl _ (swap_mem hi hj hk)

lemma last_sum (hs : s.Nonempty) (f : (κ → α) → ℝ) :
    (∑ t ∈ U, f t) = ∑ i ∈ s, ∑ t ∈ lastRank s U i, f t := by
  simp only [lastRank,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨i,hi,hl⟩ := s.exists_max_image t hs
  rw [sum_eq_single_of_mem i hi,ite_eq_left hl]
  intro j hj hne
  exact ite_eq_right fun he => hne (h.1 t ht (le_antisymm (hl _ hj) (he _ hi)))

lemma last_size (hi : i ∈ s) :
    ((lastRank s U i).card : ℝ) = U.card / (s.card : ℝ) := by
  have hs : s.Nonempty := ⟨i,hi⟩
  have he := h.last_sum hs (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [sum_congr rfl (fun j hj => congrArg Nat.cast (h.last_card hj hi)),sum_const,nsmul_eq_mul] at he
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr hs).ne'),mul_comm]
  exact he.symm

end Exchangeable

def untied (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :=
  univ.filter (Function.Injective (α := κ) (β := Fin (n+1)))

lemma untied_exchangeable [Fintype κ] (s : Finset κ) (n : ℕ) :
    Exchangeable s (untied κ n) := by
  refine ⟨fun _ ht => (mem_filter.mp ht).2,fun i _ j _ t ht => mem_filter.mpr
    ⟨mem_univ _,?_⟩⟩
  exact (show Function.Injective t from (mem_filter.mp ht).2).comp (Equiv.swap i j).injective

lemma factorial_ratio (k : ℕ) : Tendsto
    (fun n : ℕ => ((n+1).descFactorial k : ℝ) / ((n : ℝ)+1)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Tendsto (fun n : ℕ => (k : ℝ) / (n + (1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul ih
    rw [sub_zero,one_mul] at he
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,
      pow_succ]
    field_simp

lemma untied_ratio (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Tendsto (fun n => ((untied κ n).card : ℝ) / Fintype.card (κ → Fin (n+1))) atTop (𝓝 1) := by
  have h (n : ℕ) : (untied κ n).card = (n+1).descFactorial (Fintype.card κ) := by
    let e : {t : κ → Fin (n+1) // Function.Injective t} ≃ (κ ↪ Fin (n+1)) :=
      ⟨fun t => ⟨t.val,t.2⟩, fun t => ⟨t,t.injective⟩,fun _ => rfl,fun _ => rfl⟩
    rw [untied,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_embedding_eq,
      Fintype.card_fin]
  simp only [h,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact factorial_ratio _

lemma expect_limit [Fintype κ] {x : ℝ} {f : ∀ n : ℕ, (κ → Fin (n+1)) → ℝ}
    (hf : ∀ n t, 0 ≤ f n t ∧ f n t ≤ 1)
    (he : ∀ n, ∑ t ∈ untied κ n, f n t = (untied κ n).card * x) :
    Tendsto (fun n => 𝔼 t, f n t) atTop (𝓝 x) := by
  let q := fun n => ((untied κ n).card : ℝ) / Fintype.card (κ → Fin (n+1))
  have hq : Tendsto q atTop (𝓝 1) := untied_ratio κ
  have h1 := hq.mul_const x
  rw [one_mul] at h1
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hq |>.add h1
  rw [sub_self,zero_add] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) (fun n => ?_)
  · unfold q
    rw [Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,← he n]
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => (hf n t).1) (by positivity)
  · have h := sum_le_card_nsmul (univ \ untied κ n) (f n) 1 fun t _ => (hf n t).2
    rw [nsmul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),
      Nat.cast_sub (card_le_card (subset_univ _)),card_univ] at h
    rw [Fintype.expect_eq_sum_div_card,← sum_sdiff (subset_univ (untied κ n)),he]
    unfold q
    have hp : (0 : ℝ) < Fintype.card (κ → Fin (n+1)) := by positivity
    field_simp
    linarith

end Orient.Thin.Cluster
