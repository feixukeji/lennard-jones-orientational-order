import Orient.Evo.Dyn.Test

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {j : ℕ} {p : Period} {α : Type} [MeasurableSpace α]

def BitMeas (r : Run) (p : Period) :=
  ∀ (δ : Type) [MeasurableSpace δ] {X : δ → Cloud} {x : δ → Plane × Bits}, Many X →
    Measurable x → ∀ k, Measurable fun a => r.bit p (X a) (x a) k

lemma BitMeas.weight (h : BitMeas r p) {X : α → Cloud} (m : Many X) (I : Finset ℕ) :
    Measurable fun a => ENNReal.ofReal (∏ z ∈ X a, ∏ i ∈ I, r.bit p (X a) z i) :=
  (m.prod fun _ _ _ hg _ hz => Finset.measurable_fun_prod I fun i _ =>
    h _ (m.comp hg) hz i).ennreal_ofReal

def extendWord {n : ℕ} (x : Fin n → Plane × Bits) (I : Finset ℕ) (σ : Fin n → I → Bool) :
    Cloud :=
  Finset.univ.image fun i =>
    ((x i).1, (x i).2 ∪ (Finset.univ.filter (fun b => σ i b)).image Subtype.val)

lemma extended {n : ℕ} {x : Fin n → α → Plane × Bits} (mx : ∀ i, Measurable (x i))
    (I : Finset ℕ) (σ : Fin n → I → Bool) :
    Many fun a => extendWord (fun i => x i a) I σ := by
  apply Many.image
  intro i
  exact (mx i).fst.prodMk ((measurable_of_countable (fun w : Bits => w ∪
    (Finset.univ.filter (fun b => σ i b)).image Subtype.val)).comp (mx i).snd)

lemma extend_sum {n : ℕ} {x : Fin n → Plane × Bits} (hx : Function.Injective x)
    {X : Cloud} (e : X = Finset.univ.image x) (I : Finset ℕ) (f : Cloud → ℝ≥0∞) :
    ∑ σ : X → I → Bool, f (added X I σ) =
      ∑ σ : Fin n → I → Bool, f (extendWord x I σ) := by
  have m (i) : x i ∈ X := by rw [e]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
  let u : Fin n ≃ X := Equiv.ofBijective (fun i => ⟨x i,m i⟩)
    ⟨fun _ _ eq => hx (congrArg Subtype.val eq),by
      rintro ⟨y,hy⟩
      rw [e] at hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i,rfl⟩⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr u.symm (Equiv.refl _)) _ _ fun σ => congrArg f ?_
  let g := fun z : X => (z.val.1,z.val.2 ∪ (Finset.univ.filter fun i => σ z i).image Subtype.val)
  change Finset.univ.image g = Finset.univ.image (g ∘ u)
  have a : Finset.univ.image u = Finset.univ := by ext; simp
  rw [← Finset.image_image,a]

lemma MeasTest.install {f : Config → Test} (h : MeasTest f) (b : BitMeas r p) (j : ℕ) :
    MeasTest fun S => install r p j (f S) := by
  intro δ _ S X c ms mx mc
  let I := fresh r j
  let F := fun (a : δ) (Y : Cloud) =>
    ENNReal.ofReal (∏ z ∈ Y, ∏ i ∈ I, r.bit p Y z i) * f (S a) Y (c a)
  change Measurable fun a => ∑ σ : X a → I → Bool, F a (added (X a) I σ)
  apply mx.enumerate
  intro D n x m inj e
  have q (a : D) := extend_sum (inj a) (e a) I (F a.val)
  simp only [q]
  refine Finset.measurable_fun_sum _ fun σ _ => ?_
  have t := extended m I σ
  exact (b.weight t I).mul (h _ (ms.comp measurable_subtype_coe) t
    (mc.comp measurable_subtype_coe))

lemma MeasTest.tally : MeasTest (fun _ => Evo.tally) :=
  fun _ _ _ _ _ _ _ mc => (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp mc

end Orient.Evo.Dyn
