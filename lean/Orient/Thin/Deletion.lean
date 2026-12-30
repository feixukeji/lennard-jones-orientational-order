import Orient.Thin.Repulsion

/-! A deterministic energy cost per rejected particle. This argument does
not require a cluster expansion or any estimates on derivatives. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

def conf (X : Sites) : Config :=
  ⟨X,fun _ => X.finite_toSet.subset inter_subset_left⟩

lemma conf_union (X Y : Sites) : conf (X ∪ Y) = jn (conf X) (conf Y) := by
  apply Config.ext'
  simp [conf,jn,union_comm]

lemma conf_sites {p : Period} {S : Config} (h : S.val ⊆ p.domain) :
    conf (sites p S) = S := by
  apply Config.ext'
  ext x
  exact mem_sites.trans (and_iff_left_of_imp fun hx => h hx)

variable {p : Period} {X Y : Sites} {η μ t : ℝ}

def Repels (w : Window) (η : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → t ≤ η → ∀ {S : Config}, Spaced t S → ∀ {x y : Plane}, y ∈ S.val →
      0 < dist x y → dist x y < 2*t → w.hi + 2 ≤ wx w.m w.n S x

private lemma one_point (w : Window) (μ : ℝ) (S : Config) (y : Plane) :
    ham w.m w.n μ S (fun _ : Fin 1 => y) = wx w.m w.n S y - μ := by
  have he := Gen.sum_offdiag_eq_two_energy (m := w.m) (n := w.n) (fun _ : Fin 1 => y)
  simp at he
  unfold Exp.ham
  simp [show Gen.energy w.m w.n (fun _ : Fin 1 => y) = 0 by linarith]

lemma cost_one (w : Window) (hr : Repels w η) (hp : 4 < p.L) (hμ : μ ≤ w.hi)
    (ht : 0 < t) (htη : t ≤ η) {Z : Sites} {y z : Plane} (hy : y ∈ Z) (hz : z ∈ Z)
    (hne : y ≠ z) (hdom : ∀ a ∈ Z, a ∈ p.domain)
    (hs : Spaced t (p.lift (conf Z))) (hd : d p y z < 2*t) :
    p.action w.m w.n μ (conf (Z.erase y)) + 2 ≤ p.action w.m w.n μ (conf Z) := by
  let S := conf (Z.erase y)
  let x := fun _ : Fin 1 => y
  have hfi : p.fold ∘ x = x := funext fun _ => p.fold_id (hdom y hy)
  have hi : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
  have hi' : Function.Injective (p.fold ∘ x) := by rw [hfi]; exact hi
  have e : jn S (cf (p.fold ∘ x)) = conf Z := by
    rw [hfi]
    apply Config.ext'
    change range (fun _ : Fin 1 => y) ∪ (↑(Z.erase y) : Set Plane) = _
    rw [range_const,← insert_eq,← Finset.coe_insert,Finset.insert_erase hy]
    rfl
  have hclear : Disjoint (p.lift S).val {y} := by
    rw [disjoint_singleton_right,p.mem_lift,p.fold_id (hdom _ hy)]
    exact Finset.notMem_erase _ _
  have hT : (p.lift (jn S (cf (p.fold ∘ x)))).inn {y} = cf x := by
    rw [e]
    apply Config.ext'
    rw [Config.inn_carrier,inter_eq_right.mpr (singleton_subset_iff.mpr
      ((p.mem_lift _ _).mpr (by rw [p.fold_id (hdom _ hy)]; exact hy)))]
    exact range_const.symm
  have he := p.action_add hp (by linarith [w.hn] : 2 < w.n) w.hm μ hi hi'
    (Λ := {y}) (S := S) (fun _ => mem_singleton _) hclear hT
  dsimp only at he
  rw [e,one_point w,one_point w] at he
  have hsub : (p.lift S).val ⊆ (p.lift (conf Z)).val := by
    intro a ha
    rw [p.mem_lift] at ha ⊢
    exact (Finset.mem_erase.mp ha).2
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖y-z+p.shift v‖) hd
  let b := z + p.shift (-v)
  have hb : b ∈ (p.lift S).val := by
    unfold b
    rw [p.mem_lift,p.fold_add,p.fold_id (hdom z hz)]
    exact Finset.mem_erase.mpr ⟨hne.symm,hz⟩
  have hby : b ≠ y := fun h => disjoint_left.mp hclear hb h
  have hb' : b ∈ ((p.lift (conf Z)).out {y}).val := ⟨hsub hb,hby⟩
  have hd' : dist y b < 2*t := by
    unfold b
    rw [dist_eq_norm,p.shift_neg,show y - (z + -p.shift v) = y-z+p.shift v by abel]
    exact hv
  have mono {T : Config} (h : T.val ⊆ (p.lift (conf Z)).val) : Spaced t T :=
    fun a ha b hb => hs a (h ha) b (h hb)
  have h1 := hr ht htη (mono hsub) hb (dist_pos.mpr hby.symm) hd'
  have h2 := hr ht htη (mono (T := (p.lift (conf Z)).out {y}) sdiff_subset)
    hb' (dist_pos.mpr hby.symm) hd'
  change p.action w.m w.n μ S + 2 ≤ _
  linarith

theorem deletion_cost (w : Window) (hr : Repels w η) (hp : 4 < p.L) (hμ : μ ≤ w.hi)
    (hη : 0 < η) (hη' : η ≤ 1) (hh : hard η p X ≠ 0) (ha : Anchored η p X Y)
    (hd : Disjoint X Y) (hdom : ∀ a ∈ X ∪ Y, a ∈ p.domain) :
    p.action w.m w.n μ (conf X) + 2 * Y.card ≤ p.action w.m w.n μ (conf (X ∪ Y)) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with e|hy
    · simp [e]
    obtain ⟨y,hY,z,hz,hne,t,ht,htη,hdist,hsep⟩ := closest hη hh ha hd hy hdom
    have hxy : y ∈ X ∪ Y := Finset.mem_union_right _ hY
    have hs := lift_spaced (p := p) (by linarith : t ≤ p.L) (conf (X ∪ Y))
      (fun x hx b hb => hsep x hx.1 b hb.1)
    have h1 := cost_one w hr hp hμ ht htη hxy hz hne hdom hs hdist
    have hx : y ∉ X := fun h => Finset.disjoint_left.mp hd h hY
    have he : (X ∪ Y).erase y = X ∪ Y.erase y := by
      ext x; by_cases h : x = y <;> simp [h,hx]
    rw [he] at h1
    have h2 := ih (Y.erase y) (Finset.erase_ssubset hY)
      (fun a ha' => ha a (Finset.mem_erase.mp ha').2)
      (hd.mono_right (Finset.erase_subset _ _))
      (fun a h => hdom a (Finset.union_subset_union_right (Finset.erase_subset _ _) h))
    have hc : ((Y.erase y).card : ℝ) + 1 = Y.card := by
      exact_mod_cast Finset.card_erase_add_one hY
    linarith

end Orient.Thin
