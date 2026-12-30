import Orient.Rec.Fibre.Spokes

/-! The positive terms in the placement sum (2.5). All arguments include
the last layer of the hexagon, where only the incoming stars are tested. -/
noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

variable {ℓ τ : ℝ} {x : Plane} {S : Set Plane} {s : ℕ} {X Y : Patch}

lemma step_ne {z : ℝ} (h : step01 z ≠ 0) : 0 < z := by
  by_contra hn
  exact h (by simp [step01,stepFn,hn])

lemma step_one {z : ℝ} (h : 1 ≤ z) : step01 z = 1 := by
  simp [step01,stepFn,show 0 < z by linarith,show ¬0 < 1-z by linarith]

lemma rise_ne {a b z : ℝ} (hb : a < b) (h : rise a b z ≠ 0) : a < z :=
  sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hb)).mp (step_ne h))

lemma rise_one {a b z : ℝ} (hb : a < b) (h : b ≤ z) : rise a b z = 1 :=
  step_one ((one_le_div (sub_pos.mpr hb)).mpr (by linarith))

lemma fall_ne {a b z : ℝ} (hb : a < b) (h : fall a b z ≠ 0) : z < b :=
  sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hb)).mp (step_ne h))

lemma fall_one {a b z : ℝ} (hb : a < b) (h : z ≤ a) : fall a b z = 1 :=
  step_one ((one_le_div (sub_pos.mpr hb)).mpr (by linarith))

lemma vanishes {ι : Type} {f : ι → ℝ} (i : ι) (h : f i = 0) : ∏' j, f j = 0 := by
  apply HasProd.tprod_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with A ha
  exact (Finset.prod_eq_zero (ha (Finset.mem_singleton_self _)) h).symm

lemma star_ne {f : Fin 6 → Plane} (hl : 0 < ℓ) (ht : 0 < τ)
    (hs : τ ≤ 1/1000) (h : star S ℓ τ (2*τ) 1.3 x f ≠ 0) :
    Spokes ℓ x f 0.003 ∧
      ∀ z ∈ S, z ≠ x → ‖z-x‖ ≤ 1.2*ℓ → ∃ i, f i = z := by
  unfold Concrete.star at h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  constructor
  · apply spokes_of_err hl (by positivity : 0 ≤ 2*τ) (by linarith)
    intro i
    have t := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp a i (Finset.mem_univ i))
    have e := mul_ne_zero_iff.mp t.1
    exact ⟨(fall_ne (by linarith) e.1).le,(fall_ne (by linarith) e.2).le,
      (div_pos_iff_of_pos_right (by positivity : 0 < ℓ^2)).mp
        (lt_trans (by norm_num) (rise_ne (by norm_num) t.2))⟩
  intro z hz ne d
  by_contra hn
  have e : rise 1.3 1.34 (‖z-x‖/ℓ) = 0 := by
    by_contra he
    have u := (lt_div_iff₀ hl).mp (rise_ne (by norm_num) he)
    linarith
  exact b (vanishes ⟨z,hz⟩ (by
    rw [ite_eq_right (show ¬(z = x ∨ z ∈ range f) from not_or.mpr ⟨ne,hn⟩)]
    exact e))

lemma frame_of_factor (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (m : X ∈ placements S x s) (h : factor S ℓ τ s X ≠ 0) : Frame S ℓ s X := by
  have u (v) (hv : v ∈ ball (4*s)) :=
    star_ne (S := S) (x := X v) (f := fan X v) hl ht hs
      (fun e => h (Finset.prod_eq_zero hv e))
  exact ⟨fun _ hv => m.2.2.1 hv,fun _ hv => (u _ hv).1,fun _ hv => (u _ hv).2⟩

lemma unique_placement (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (m : X ∈ placements S x s) (h : factor S ℓ τ s X ≠ 0)
    (n : Y ∈ placements S x s) (g : factor S ℓ τ s Y ≠ 0) (e : X (1,0) = Y (1,0)) :
    X = Y := by
  have a := frame_of_factor hl ht hs m h
  have b := frame_of_factor hl ht hs n g
  funext v
  by_cases hv : v ∈ ball (4*s+1)
  · exact a.agree b hl (m.1.trans n.1.symm) e _ hv
  exact (m.2.2.2 v hv).trans (n.2.2.2 v hv).symm

lemma first_spoke (hl : 0 < ℓ) (h : Frame S ℓ s X) (g : Frame S ℓ s Y) (e : X 0 = Y 0) :
    ∃ i, Y (eu i) = X (1,0) := by
  have u : |‖X (1,0)-X 0‖-ℓ| ≤ 0.003*ℓ := by
    simpa only [fan,zero_add,show eu 0 = (1,0) by rfl] using (h.spokes _ (zero_mem _)).length 0
  rw [e,abs_le] at u
  have mem : (1,0) ∈ ball (4*s+1) := by
    simpa only [zero_add,show eu 0 = (1,0) by rfl] using step_mem (zero_mem (4*s)) 0
  obtain ⟨i,hi⟩ := g.full _ (zero_mem _) _ (h.mem _ mem)
    (by intro eq; rw [eq,sub_self,norm_zero] at u; linarith) (by linarith)
  exact ⟨i,by simpa only [fan,zero_add] using hi⟩

lemma rotate_mem (m : X ∈ placements S x s) (a : Fin 6) :
    X ∘ turn a false ∈ placements S x s := by
  refine ⟨by simpa using m.1,fun _ h _ g e =>
    turn_inj a (m.2.1 ((turn_mem _ _).mpr h) ((turn_mem _ _).mpr g) e),
    fun _ h => m.2.2.1 ((turn_mem _ _).mpr h),fun v hv => m.2.2.2 _ ?_⟩
  exact mt (turn_mem _ _).mp hv

lemma chart_ok (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (m : X ∈ placements S x s) (h : 0 < factor S ℓ τ s X) :
    chart S ℓ τ x s ∈ placements S x s ∧ 0 < factor S ℓ τ s (chart S ℓ τ x s) := by
  let A := {i : Fin 6 | ∃ Y ∈ placements S x s, 0 < factor S ℓ τ s Y ∧ Y (1,0) = X (eu i)}
  let F := Finset.univ.filter (· ∈ A)
  have a : F.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,X,m,h,rfl⟩⟩
  obtain ⟨i,hi,lo⟩ := F.exists_min_image (fun i => Code.key (X (eu i))) a
  obtain ⟨Y,n,g,e⟩ := (Finset.mem_filter.mp hi).2
  have t : ∃ Y ∈ placements S x s, 0 < factor S ℓ τ s Y ∧
      ∀ Z ∈ placements S x s, 0 < factor S ℓ τ s Z → Code.key (Y (1,0)) ≤ Code.key (Z (1,0)) := by
    refine ⟨Y,n,g,fun Z mz gz => ?_⟩
    obtain ⟨l,el⟩ := first_spoke hl (frame_of_factor hl ht hs mz gz.ne')
      (frame_of_factor hl ht hs m h.ne') (mz.1.trans m.1.symm)
    rw [e,← el]
    exact lo l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Z,mz,gz,el.symm⟩)
  unfold chart
  unfold Code.key at t
  dsimp only
  rw [dite_eq_left t]
  exact ⟨t.choose_spec.1,t.choose_spec.2.1⟩

lemma chart_of_gate (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (h : 0 < gateOn S ℓ τ x s) :
    chart S ℓ τ x s ∈ placements S x s ∧ 0 < factor S ℓ τ s (chart S ℓ τ x s) := by
  by_contra hn
  have t : (∑' Y : placements S x s, factor S ℓ τ s Y.val) ≤ 0 := by
    exact tsum_nonpos fun Y => le_of_not_gt fun g => hn (chart_ok hl ht hs Y.property g)
  exact h.not_ge (min_le_of_right_le (max_le le_rfl (div_nonpos_of_nonpos_of_nonneg t (by norm_num))))

theorem gate_one (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (m : X ∈ placements S x s) (h : ∀ a, factor S ℓ τ s (X ∘ turn a false) = 1) :
    gateOn S ℓ τ x s = 1 := by
  let f : Fin 6 → placements S x s := fun a => ⟨_,rotate_mem m a⟩
  have e (i) : (f i).val (1,0) = X (eu i) := by
    change X (turn i false (eu 0)) = _
    rw [turn_eu,add_zero]
  have mem (i) : eu i ∈ ball (4*s+1) := by simpa only [zero_add] using step_mem (zero_mem (4*s)) i
  have inj : Function.Injective f := by
    intro i k eq
    exact eu_inj (m.2.1 (mem i) (mem k) (by rw [← e,← e,eq]))
  have t : factor S ℓ τ s X = 1 := by simpa [Function.comp_def,turn_id] using h 0
  have off (Z : placements S x s) (hz : Z ∉ Finset.univ.image f) : factor S ℓ τ s Z.val = 0 := by
    by_contra ne
    obtain ⟨i,hi⟩ := first_spoke hl (frame_of_factor hl ht hs Z.property ne)
      (frame_of_factor hl ht hs m (by rw [t]; norm_num)) (Z.property.1.trans m.1.symm)
    exact hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext
      (unique_placement hl ht hs (f i).property (by change factor _ _ _ _ (X ∘ _) ≠ 0; rw [h]; norm_num)
        Z.property ne ((e i).trans hi))⟩)
  rw [gateOn,tsum_eq_sum off,Finset.sum_image inj.injOn]
  have u (i) : factor S ℓ τ s (f i).val = 1 := h i
  simp_rw [u]
  norm_num

end Orient.Rec.Fibre
