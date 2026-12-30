import Orient.Rec.Packing
import Orient.Design.Walls

/-! §5.3. A first insertion estimate controls a change of colours by
deleting the affected particles and inserting their new colours. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec

variable {p : Period} {η L δ : ℝ} {V : Correction} {X : Cloud}

def Central (p : Period) (X : Cloud) := ∀ x ∈ X, x.1 ∈ p.domain

lemma erase_bound (v : opBound η L V 1 δ) (hp : L ≤ p.L)
    (sep : separated p η X) (dom : Central p X) {a} (ha : a ∈ X) :
    |V p X - V p (X.erase a)| ≤ δ := by
  let e := X.equivFin.symm
  let u := fun i => (e i).val
  let x := fun i => (u i).1
  let σ := fun i => (u i).2
  let j := e.symm ⟨a,ha⟩
  let o := fun _ : Fin 1 => ((j,none) : Op X.card)
  have inj : Function.Injective u := fun _ _ h => e.injective (Subtype.ext h)
  have ok : allowed η p x o :=
    ⟨fun i k ne => sep _ (e i).property _ (e k).property (inj.ne ne),
      fun i k ne => (ne (Subsingleton.elim i k)).elim⟩
  have one : tree (some p) x o = 1 := by
    simp [tree,Fin.forall_fin_one]
    decide
  have t := v p hp _ x σ o ok
  rw [one,mul_one,List.ofFn_succ,List.ofFn_zero] at t
  have eq : (fun i => (rep (some p) (x i),σ i)) = u := by
    funext i
    change (p.wrap (u i).1,(u i).2) = _
    rw [p.wrap_eq (dom _ (e i).property)]
  have all : Finset.univ.image u = X := by
    ext b
    rw [Finset.mem_image]
    exact ⟨fun ⟨i,_,h⟩ => h ▸ (e i).property,fun h =>
      ⟨e.symm ⟨b,h⟩,Finset.mem_univ _,by simp [u]⟩⟩
  have uj : u j = a := by simp [u,j]
  simp only [o,mixed,sector,eq,Finset.image_erase inj,all,uj] at t
  exact t

lemma remove_bound (v : opBound η L V 1 δ) (hp : L ≤ p.L)
    (sep : separated p η X) (dom : Central p X) {S : Cloud} (h : S ⊆ X) :
    |V p X - V p (X \ S)| ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ss := Finset.insert_subset_iff.mp h
    have m := Finset.mem_sdiff.mpr ⟨ss.1,ha⟩
    have d : Central p (X \ S) := fun x hx => dom x (Finset.mem_sdiff.mp hx).1
    have s : separated p η (X \ S) := fun x hx y hy =>
      sep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have e : X \ insert a S = (X \ S).erase a := by
      ext; simp; tauto
    rw [e,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ (V p (X \ S)) _).trans (add_le_add (ih ss.2) (erase_bound v hp s d m))

def zero (a : Plane × Bits) : Plane × Bits := (a.1,∅)
def mask (k : ℕ) (a : Plane × Bits) := (a.1,a.2.filter (· ≤ k))
def affected (k : ℕ) (X : Cloud) := X.filter fun a => ∃ i ∈ a.2, i ≤ k

lemma relabel_bound (v : opBound η L V 1 δ) (hp : L ≤ p.L)
    (sep : separated p η X) (dom : Central p X) (hη : 0 < η)
    (S : Cloud) (ss : S ⊆ X) {f g : Plane × Bits → Plane × Bits}
    (hf : ∀ a, (f a).1 = a.1) (hg : ∀ a, (g a).1 = a.1)
    (he : ∀ a ∈ X \ S, f a = g a) :
    |V p (X.image f) - V p (X.image g)| ≤ 2*S.card*δ := by
  have move (u : Plane × Bits → Plane × Bits) (hu : ∀ a, (u a).1 = a.1) :
      |V p (X.image u) - V p ((X \ S).image u)| ≤ S.card*δ := by
    have inj : InjOn u (X : Set (Plane × Bits)) := by
      intro a ha b hb e
      exact fst_inj hη sep ha hb ((hu a).symm.trans ((congrArg Prod.fst e).trans (hu b)))
    have t : separated p η (X.image u) := by
      intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      rw [hu,hu]
      exact sep x hx y hy (fun e => ne (congrArg u e))
    have d : Central p (X.image u) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      rw [hu]
      exact dom _ hx
    have eq : (X \ S).image u = X.image u \ S.image u := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨ma,na⟩ := Finset.mem_sdiff.mp ha
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ma,fun h => ?_⟩
        obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
        exact na ((inj (ss hy) ma e) ▸ hy)
      intro hz
      obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
        ⟨hx,fun m => hn (Finset.mem_image_of_mem u m)⟩)
    have r := remove_bound v hp t d (Finset.image_mono u ss)
    rw [Finset.card_image_of_injOn (inj.mono ss)] at r
    rw [eq]
    exact r
  have q := move f hf
  rw [Finset.image_congr he] at q
  exact (abs_sub_le _ (V p ((X \ S).image g)) _).trans (by
    rw [abs_sub_comm _ (V p (X.image g))]
    linarith [move g hg])

lemma mask_bound (v : opBound η L V 1 δ) (hp : L ≤ p.L)
    (sep : separated p η X) (dom : Central p X) (hη : 0 < η) (k : ℕ) :
    |V p (keepBits k X) - V p (X.image zero)| ≤ 2*(affected k X).card*δ := by
  apply relabel_bound (f := mask k) (g := zero) v hp sep dom hη (affected k X) (Finset.filter_subset _ _)
    (fun _ => rfl) (fun _ => rfl)
  intro a ha
  obtain ⟨m,h⟩ := Finset.mem_sdiff.mp ha
  have e : a.2.filter (· ≤ k) = ∅ := by
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      h (Finset.mem_filter.mpr ⟨m,i,Finset.mem_filter.mp hi⟩)
  simp only [mask,zero,e]

end Orient.Rec
