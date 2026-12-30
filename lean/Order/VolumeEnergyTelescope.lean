import Order.VolumeEnergyRead
import Order.VolumeEnergyGeometry

/-! Deletions in a common numbering. The same telescope applies to
values and to first operations at a retained mark. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Thin Concrete Flow.Restrict

variable {r : Run} {j k m : ℕ} {d : Disc} {x : Args k} {σ : Fin k → Bits}
  {J I : Finset (Fin k)} {A : Cloud} {l : List (Op k)} {u : Plane}
  {V : Correction} {M : ℝ} {o : Op k}

lemma first_cmp (h : Volume.admissible r j d x σ o) (v : Valid r j d x σ J A)
    (nn : 0 ≤ M) (b : control r j d V M) :
    |cmp d V x σ [o] J A| ≤ M * weight d (x o.1) := by
  by_cases hi : o.1 ∈ J
  · let e := Fintype.equivFin (↥J ⊕ ↥A)
    let i : J := ⟨o.1,hi⟩
    have v' := v.number (tuple h) e
    have ok : Volume.admissible r j d (coords e x) (colours e σ) (e (.inl i),o.2) :=
      ⟨v'.ball,v'.sep,v'.col,h.2.2.2⟩
    have est := b _ _ _ _ ok
    rw [coords_old] at est
    have compat : Compatible d.e [o] := by intro a ha; rw [List.mem_singleton.mp ha]; exact h.2.2.2
    have mem : ∀ a ∈ [o], a.1 ∈ J := by simpa
    rw [cmp_full e V x σ compat mem]
    have e1 : List.ofFn (word e [o] mem) = [(e (.inl i),o.2)] := by
      change List.ofFn (fun _ : Fin 1 => ((e (.inl i),o.2) : Op _)) = _
      rw [List.ofFn_succ,List.ofFn_zero]
    rw [e1]
    exact est
  rw [cmp_zero (by exact ⟨o,by simp,hi⟩),abs_zero]
  exact mul_nonneg nn (nn_weight _ _)

def Steps (r : Run) (j : ℕ) (d : Disc) (u : Plane) (V : Correction) (n : ℕ) (M : ℝ) :=
  ∀ k (x : Args k) (σ : Fin k → Bits), Tuple r j d x σ → ∀ i : Fin k,
    ‖x i-u‖ ≤ 2*K₀ r.a*r.a.R j → ∀ l : List (Op k), l.length = n →
    Compatible d.e l → (∀ o ∈ l, o.1 ≠ i) → |delta d V x σ ((i,none)::l) univ| ≤ M

private lemma drop (h : Tuple r j d x σ) (v : Valid r j d x σ J A)
    (comp : Compatible d.e l) (mem : ∀ o ∈ l, o.1 ∈ J)
    (steps : Steps r j d u V l.length M) (e : Numbering J A m)
    (i : Fin m) (near : ‖coords e x i-u‖ ≤ 2*K₀ r.a*r.a.R j)
    (fresh : ∀ o ∈ l, ∀ hi : o.1 ∈ J, e (.inl ⟨o.1,hi⟩) ≠ i)
    {B : Finset (Fin k)} {C : Cloud} (sub : C ⊆ A) (ok : Aligned e B C (univ.erase i)) :
    |cmp d V x σ l J A - cmp d V x σ l (J ∩ B) C| ≤ M := by
  have ctl := steps _ _ _ (v.number h e) i near (List.ofFn (word e l mem))
    List.length_ofFn (by
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact comp _ (l.get_mem j)) (by
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact fresh _ (l.get_mem j) _)
  rw [cmp_full e V x σ comp mem,cmp_read e sub V x σ comp mem ok]
  simp only [delta,mixed] at ctl ⊢
  rw [sub_sub_sub_comm]
  exact ctl

private lemma telescope {α : Type} [DecidableEq α] (D : Finset α) (f : Finset α → ℝ)
    (h : ∀ T ⊆ D, ∀ a ∈ T, |f T - f (T.erase a)| ≤ M) :
    |f D - f ∅| ≤ (D.card:ℝ)*M := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have prev := ih fun T sub => h T (sub.trans (subset_insert _ _))
    have step := h _ (Finset.Subset.refl _) a (mem_insert_self _ _)
    rw [erase_insert ha] at step
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ (f D) _).trans ((add_le_add step prev).trans_eq (add_comm _ _))

lemma changed (sc : Flow.Exponent.Scale r j d.p) (h : Tuple r j d x σ)
    (a : alignedChange r j d u x σ I J A) (comp : Compatible d.e l)
    (fresh : ∀ i ∈ I \ J, ∀ o ∈ l, o.1 ≠ i)
    (nn : 0 ≤ M) (steps : Steps r j d u V l.length M) :
    |cmp d V x σ l J A - cmp d V x σ l I ∅| ≤
      2 * Flow.packing r.a * (r.a.R j:ℝ)^2 * M := by
  have pn := Flow.packing_nn r.a
  by_cases mem : ∀ o ∈ l, o.1 ∈ J
  case neg =>
    push Not at mem
    obtain ⟨o,ho,no⟩ := mem
    have ni : o.1 ∉ I := fun i => fresh o.1 (mem_sdiff.mpr ⟨i,no⟩) o ho rfl
    rw [cmp_zero ⟨o,ho,no⟩,cmp_zero ⟨o,ho,ni⟩,sub_self,abs_zero]
    positivity
  let after (T : Cloud) := cmp d V x σ l J T
  let prior (T : Finset (Fin k)) := cmp d V x σ l (T ∪ J) ∅
  have ins : |after A - after ∅| ≤ (A.card:ℝ) * M := by
    refine telescope A after fun T ht y hy => ?_
    let e := Fintype.equivFin (↥J ⊕ ↥T)
    let c : T := ⟨y,hy⟩
    have v := (valid a).sub (Finset.Subset.refl _) ht
    have est := drop h v comp mem steps e (e (.inr c))
      (by rw [coords_new]; exact a.2.2.1 _ (ht hy))
      (fun _ _ _ => by simp) (erase_subset y T) (remove_new e c)
    rw [inter_univ] at est
    exact est
  have del : |prior (I \ J) - prior ∅| ≤ ((I \ J).card:ℝ) * M := by
    refine telescope (I \ J) prior fun T ht i hi => ?_
    let K := T ∪ J
    let e := Fintype.equivFin (↥K ⊕ ↥(∅ : Cloud))
    let c : K := ⟨i,mem_union_left _ hi⟩
    have inside : ∀ o ∈ l, o.1 ∈ K := fun o ho => mem_union_right _ (mem o ho)
    have est := drop h (h.empty K) comp inside steps e (e (.inl c))
      (by rw [coords_old]; exact a.2.1 _ (ht hi))
      (fun o ho _ eq => fresh i (ht hi) o ho (congrArg Subtype.val (Sum.inl.inj (e.injective eq))))
      (Finset.Subset.refl _) ((full e).erase c)
    have out := (mem_sdiff.mp (ht hi)).2
    have eq : K ∩ univ.erase c.val = T.erase i ∪ J := by
      ext y
      by_cases hy : y = i <;> simp [K,c,hy,out]
    rw [eq] at est
    exact est
  unfold prior at del
  rw [sdiff_union_of_subset a.1,empty_union] at del
  refine (abs_sub_le _ (after ∅) _).trans ((add_le_add ins ((abs_sub_comm _ _).le.trans del)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (size sc h a) nn

end Orient.Evo.Volume.Energy
