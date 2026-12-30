import Order.FlowCharge
import Order.FlowFarDefs
import Order.MixedExpProduct

/-! Expand the near deletions before applying the exponential chain rule.
For the remaining word we keep the original order and all multiplicities. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin

variable {k : ℕ} {s : Set (Args k)} {x : Args k} {f : SectorFn k}
  {l : List (Op k)} {F : Finset (Fin k)}

def retainedWord {k : ℕ} (F : Finset (Fin k)) (l : List (Op k)) :=
  ∀ o ∈ l, o.2 = none → o.1 ∈ F

lemma retainedWord.sub {a : List (Op k)} (h : retainedWord F l) (ha : a.Sublist l) :
    retainedWord F a := fun o m => h o (ha.subset m)

lemma vertex_mixed (keep : retainedWord F l) (I : Finset (Fin k)) (f : SectorFn k)
    (x : Args k) (B : Finset (Fin k)) :
    mixed l (fun y D => f y (vertex I F D)) x B = mixed l f x (vertex I F B) := by
  induction l generalizing x B with
  | nil => rfl
  | cons o l ih =>
    have tail : retainedWord F l := fun a ha => keep a (List.mem_cons_of_mem _ ha)
    rcases o with ⟨i,_|d⟩
    · have hi : i ∈ F := keep _ (List.mem_cons_self ..) rfl
      have e : vertex I F (B.erase i) = (vertex I F B).erase i := by
        ext a
        by_cases q : a = i
        · simp [vertex,q,hi]
        simp [vertex,q]
      simp only [mixed,ih tail,e]
    simp only [mixed,ih tail]

lemma vertex_top (keep : retainedWord F l) (I : Finset (Fin k)) (f : SectorFn k)
    (x : Args k) :
    mixed l (fun y D => f y (vertex I F D)) x Finset.univ = mixed l f x I := by
  rw [vertex_mixed keep]
  have e : vertex I F Finset.univ = I := by ext; simp [vertex]
  rw [e]

private lemma deletion_step (hs : IsOpen s) (hx : x ∈ s) (hf : SmoothOn l.length s f)
    (I : Finset (Fin k)) (i : Fin k) :
    ∃ J, (J = I ∨ J = I.erase i) ∧
      |mixed l (mixed [(i,none)] f) x I| ≤ 2 * |mixed l f x J| := by
  have e : mixed l (mixed [(i,none)] f) x I = mixed l f x I - mixed l f x (I.erase i) := by
    rw [← mixed_erase]
    exact mixed_sub hs hf (g := fun y A => f y (A.erase i)) (fun _ => hf _) l le_rfl hx I
  rw [e]
  have h := abs_sub (mixed l f x I) (mixed l f x (I.erase i))
  rcases le_total |mixed l f x I| |mixed l f x (I.erase i)| with a|a
  · exact ⟨I.erase i,.inr rfl,by linarith⟩
  exact ⟨I,.inl rfl,by linarith⟩

theorem expand_near (hs : IsOpen s) (hx : x ∈ s) (hf : SmoothOn l.length s f)
    (near : Fin k → Prop) (ok : ∀ i, (i,none) ∈ l → i ∉ F → near i) :
    ∃ (m a : List (Op k)) (I : Finset (Fin k)), m.Sublist l ∧ l.Perm (m ++ a) ∧
      retainedWord F m ∧ (∀ o ∈ a, near o.1) ∧ Finset.univ \ I ⊆ deletions l ∧
      |mixed l f x Finset.univ| ≤ 2^l.length * |mixed m f x I| := by
  induction l using List.reverseRecOn generalizing f with
  | nil => exact ⟨[],[],Finset.univ,by simp,by simp,by simp [retainedWord],
      by simp,by simp,by simp⟩
  | append_singleton l o ih =>
    have sub := (List.prefix_append l [o]).sublist
    have d : deletions l ⊆ deletions (l++[o]) :=
      fun _ h => deletion_mem.mpr (sub.subset (deletion_mem.mp h))
    simp only [List.length_append,List.length_singleton] at hf ⊢
    obtain ⟨m,a,I,sm,perm,keep,na,miss,b⟩ :=
      ih (hf.mixed hs [o] (m := l.length) le_rfl) (fun i hi => ok i (sub.subset hi))
    rw [MixedExp.append l [o] f]
    by_cases retain : o.2 = none → o.1 ∈ F
    · refine ⟨m++[o],a,I,sm.append (List.Sublist.refl _),(perm.append_right _).trans ?_,
        ?_,na,miss.trans d,?_⟩
      · rw [List.append_assoc,List.append_assoc]
        exact List.perm_append_comm.append_left m
      · intro i hi
        rcases List.mem_append.mp hi with h|h
        · exact keep i h
        exact (List.mem_singleton.mp h).symm ▸ retain
      rw [MixedExp.append m [o] f]
      exact b.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ l.length)) (abs_nonneg _))
    push Not at retain
    obtain ⟨i,d'⟩ := o
    obtain ⟨rfl,out⟩ : d' = none ∧ i ∉ F := retain
    have mem : (i,none) ∈ l ++ [(i,none)] := by simp
    have sm' := hf.lower (sm.length_le.trans (Nat.le_succ _))
    obtain ⟨J,jj,bound⟩ := deletion_step hs hx sm' I i
    refine ⟨m,a++[(i,none)],J,sm.trans sub,?_,keep,?_,?_,?_⟩
    · rw [← List.append_assoc]
      exact perm.append_right _
    · intro o ho
      rcases List.mem_append.mp ho with h|h
      · exact na o h
      rw [List.mem_singleton.mp h]
      exact ok i mem out
    · rcases jj with rfl|rfl
      · exact miss.trans d
      intro v hv
      by_cases e : v = i
      · exact e.symm ▸ deletion_mem.mpr mem
      exact d (miss (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_erase.mpr ⟨e,h⟩)⟩))
    rw [pow_succ,mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left bound (by positivity))

end Orient.Evo.Flow
