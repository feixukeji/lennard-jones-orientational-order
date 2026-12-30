import Orient.Swap.Raw.Point

/-! Joint continuity from bounds on coordinate derivatives. A neighbourhood
of the identity in the full map space need not control all positions, so we
only replace the finitely many coordinates read by the channel. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Swap.Jet.Normalizer
open Concrete

variable {C : Cloud} {g : Fun} {B : ℝ}

private lemma line_continuous (o : Dir) :
    Continuous fun y : Map × ℝ => line y.1 o y.2 := by
  unfold line
  exact continuous_fst.update o.1 (by fun_prop)

private lemma step {o : Dir}
    (der : ∀ᶠ u in 𝓝 (id : Map),
      DifferentiableAt ℝ (fun t => g (line u o t)) 0 ∧ ‖diff o g u‖ ≤ B)
    {v : Map → Map} {s : Map → ℝ}
    (prev : Tendsto v (𝓝 id) (𝓝 id) ∧ Tendsto (fun u => g (v u)) (𝓝 id) (𝓝 (g id)))
    (hs : Tendsto s (𝓝 id) (𝓝 0)) :
    let w := fun u => line (v u) o (s u)
    Tendsto w (𝓝 id) (𝓝 id) ∧ Tendsto (fun u => g (w u)) (𝓝 id) (𝓝 (g id)) := by
  intro w
  have joint : Tendsto (fun y : Map × ℝ => line y.1 o y.2)
      (𝓝 ((id : Map),(0:ℝ))) (𝓝 (id : Map)) := by
    simpa only [at_zero] using (line_continuous o).tendsto ((id : Map),(0:ℝ))
  refine ⟨joint.comp (prev.1.prodMk_nhds hs),?_⟩
  obtain ⟨V,hV,I,hI,ok⟩ := mem_nhds_prod_iff.mp (joint.eventually der)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hI
  have small : Tendsto (fun u => g (w u) - g (v u)) (𝓝 id) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => B*‖s u‖) ?_ (by simpa using hs.norm.const_mul B)
    filter_upwards [prev.1 hV,hs (Metric.ball_mem_nhds (0:ℝ) hδ)] with u hu ht
    have good (t) (h : t ∈ Metric.ball (0:ℝ) δ) :
        HasDerivAt (fun b => g (line (v u) o b)) (diff o g (line (v u) o t)) t ∧
          ‖diff o g (line (v u) o t)‖ ≤ B := by
      have m := ok (show (v u,t) ∈ V ×ˢ I from ⟨hu,sub h⟩)
      exact ⟨line_deriv m.1,m.2⟩
    have lip := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => g (line (v u) o t)) (fun t h => (good t h).1.differentiableAt)
      (fun t h => by rw [(good t h).1.deriv]; exact (good t h).2)
      (Metric.mem_ball_self hδ) ht
    simpa only [at_zero,sub_zero] using lip
  simpa only [sub_add_cancel,zero_add] using small.add prev.2

lemma continuous_of_positions (S : Finset Plane)
    (reads : ∀ u v : Map, (∀ x ∈ S, u x = v x) → g u = g v)
    (der : ∀ x ∈ S, ∀ i : Fin 2, ∀ᶠ u in 𝓝 (id : Map),
      DifferentiableAt ℝ (fun t => g (line u (x,i) t)) 0 ∧ ‖diff (x,i) g u‖ ≤ B) :
    ContinuousAt g id := by
  let part := fun (T : Finset Plane) (u : Map) (x : Plane) => if x ∈ T then u x else x
  have aux (T : Finset Plane) (sub : T ⊆ S) :
      Tendsto (part T) (𝓝 id) (𝓝 id) ∧
        Tendsto (fun u => g (part T u)) (𝓝 id) (𝓝 (g id)) := by
    induction T using Finset.induction_on with
    | empty =>
      have e (u) : part ∅ u = id := by ext1 x; simp [part]
      simp only [show part ∅ = fun _ => id from funext e]
      exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
    | @insert x T out ih =>
      have hx := sub (Finset.mem_insert_self x T)
      let t := fun (i : Fin 2) (u : Map) => (u x - x) i
      have ht (i) : Tendsto (t i) (𝓝 id) (𝓝 0) := by
        have h : Continuous (t i) := by unfold t; fun_prop
        simpa [t] using h.tendsto id
      have first := step (der x hx 0) (ih (fun _ h => sub (Finset.mem_insert_of_mem h))) (ht 0)
      have second := step (der x hx 1) first (ht 1)
      have eq : part (insert x T) = fun u =>
          line (line (part T u) (x,0) (t 0 u)) (x,1) (t 1 u) := by
        funext u y
        by_cases e : y = x
        · subst y
          simp only [line,Function.update_self,part,Finset.mem_insert_self,ite_eq_left,
            ite_eq_right out]
          ext i
          fin_cases i <;> simp [t]
        simp [part,line,e]
      rw [eq]
      exact second
  have eq : g = fun u => g (part S u) :=
    funext fun u => reads _ _ fun x hx => (ite_eq_left hx).symm
  exact (aux S (Finset.Subset.refl _)).2.congr (fun u => (congrFun eq u).symm)

lemma normalizer_positions {r : Run} {j : ℕ} {p : Period} {z : Plane}
    (lab : r.labels j C) (u v : Map) (h : ∀ x ∈ C.image Prod.fst, u x = v x) :
    normalizer r j p z C lab.val u = normalizer r j p z C lab.val v := by
  have move : Run.move p u C = Run.move p v C :=
    Finset.image_congr fun x hx => Prod.ext
      (congrArg p.wrap (h x.1 (Finset.mem_image_of_mem Prod.fst hx))) rfl
  have label : relabel r j p lab.val u = relabel r j p lab.val v := by
    ext1 i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,e⟩ := lab.property.2.1 i hi
      simp only [relabel,ite_eq_left hi,e,h _ (Finset.mem_image_of_mem Prod.fst hx)]
    simp [relabel,hi]
  have eq : moved r j p z C lab.val u = moved r j p z C lab.val v :=
    Prod.ext rfl (Prod.ext move label)
  rw [normalizer,normalizer,eq]

lemma integral_continuous {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {w : α → Fun} {X : Cloud} {r : Run} {j : ℕ} {p : Period} {z : Plane}
    (sub : C ⊆ X) (lab : r.labels j C) (m : Slices w)
    (eq : normalizer r j p z C lab.val =ᶠ[𝓝 (id : Map)] fun u => ∫ x, w x u ∂μ)
    (dom : Dom X 7 w B) : ContinuousAt (normalizer r j p z C lab.val) id := by
  have smooth := (integral_partials m eq dom [] (by simp) (by simp)).2.2 (by simp)
  refine continuous_of_positions (B := B * μ.real univ) (C.image Prod.fst)
    (normalizer_positions lab) ?_
  intro x hx i
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hx
  have allowed : Allowed X (x,i) := ⟨y,sub hy,e⟩
  have mem : ∀ o ∈ [(x,i)], Allowed X o := by simpa using allowed
  have len : [(x,i)].length ≤ 7 := by simp
  have deriv := (integral_partials m eq dom [(x,i)] len mem).2.1
  filter_upwards [smooth _ allowed,deriv,(dom [(x,i)] len mem).1] with u d he bound
  refine ⟨d,?_⟩
  change ‖Run.partials [(x,i)] (normalizer r j p z C lab.val) u‖ ≤ _
  rw [he]
  exact norm_integral_le_of_norm_le_const (ae_of_all μ fun y => by
    rw [Real.norm_eq_abs]; exact bound y)

end Orient.Swap.Jet.Normalizer
