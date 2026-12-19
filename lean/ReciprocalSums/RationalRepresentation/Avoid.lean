import ReciprocalSums.RationalRepresentation.Walk

namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Chord ReciprocalSums.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : ℕ} {i j k : Fin n} {a b : ℚ} {y : Fin n → ℝ}

private def fresh (K : Finset (Fin n)) (f : Finset (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  (∀ l ∈ K, ∀ m ∈ K, l ≠ m → x l ≠ x m) ∧ (∀ l ∈ K, ∀ z ∈ f, x l ≠ z l)

private theorem fresh_near {K : Finset (Fin n)} {f : Finset (Fin n → ℝ)}
    (h : fresh K f y) : ∀ᶠ z in 𝓝 y, fresh K f z := by
  unfold fresh
  refine Filter.Eventually.and ((eventually_all_finset K).mpr ?_) ((eventually_all_finset K).mpr ?_)
  · intro l hl
    refine (eventually_all_finset K).mpr ?_
    intro m hm
    by_cases e : l = m
    · exact Eventually.of_forall fun _ he => False.elim (he e)
    have hc : ContinuousAt (fun z : Fin n → ℝ => z l - z m) y := by fun_prop
    filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (h.1 l hl m hm e))] with z hz
    exact fun _ => sub_ne_zero.mp hz
  · intro l hl
    refine (eventually_all_finset f).mpr ?_
    intro z hz
    exact (continuous_apply l).continuousAt.eventually_ne (h.2 l hl z hz)

private theorem move_triangle {P : Tri ℝ} (hp : Bright P) (hn : P.1 ≠ P.2.1)
    {V : Set (Tri ℝ)} (hv : V ∈ 𝓝 P) (s : Finset ℝ) :
    ∃ U ∈ V, Bright U ∧ U.1 ≠ U.2.1 ∧ sum U = sum P ∧ recsum U = recsum P ∧ U.2.2 ∉ s := by
  obtain ⟨e,he,hu⟩ : ∃ e : ℝ, e^2=1 ∧ 0 < e*(P.1-P.2.1) := by
    rcases lt_or_gt_of_ne hn with h₁|h₁
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,one_pow _,by linarith⟩
  let A := sum P
  let B := recsum P
  have hz : live A B P.2.2 := at_live hp rfl rfl hn
  let w : ℝ → Tri ℝ := arc A B e
  have h₀ : w P.2.2 = P := arc_sep hp rfl rfl he hu
  have hc : ContinuousAt w P.2.2 := continuous_arc (e:=e) hz
  have hV : w ⁻¹' V ∈ 𝓝 P.2.2 := hc.preimage_mem_nhds (by rwa [h₀])
  have ht : {t | live A B t} ∩ w ⁻¹' V ∈ 𝓝 P.2.2 :=
    inter_mem (live_around hz) hV
  obtain ⟨t,⟨hlt,hwt⟩,hts⟩ := (infinite_of_mem_nhds P.2.2 ht).exists_notMem_finset s
  have hl : live A B t := hlt
  have hb : Bright (w t) := (arc_bright hl he).1
  have hd : (w t).1 ≠ (w t).2.1 :=
    sub_ne_zero.mp (right_ne_zero_of_mul (arc_bright hl he).2.ne')
  have hs : sum (w t) = A := arc_sum (a:=A) (b:=B) (e:=e) (z:=t)
  have hform : form (A*B) (w t) = 0 := arc_on hl he
  have hr : recsum (w t) = B := form_recsum (P:=w t) (a:=A) (b:=B) hb hs hform
  exact ⟨w t,hwt,hb,hd,hs,hr,hts⟩

/-- Change the leaf coordinate, avoiding an arbitrary finite list,
without moving any of the other leaves. -/
theorem Three.shift_leaf {r : Fin n → ℚ} (h : Three i j k) (hr : level a b r)
    (ht : tags i j r) {V : Set (Fin n → ℝ)} (hv : V ∈ 𝓝 (lift r)) (s : Finset ℝ) :
    ∃ w ∈ cloud a b i j, w ∈ V ∧ w k ∉ s ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → w l = lift r l := by
  let P := pick i j k (lift r)
  have hp : Bright P := hr.cast.pick_pos i j k
  have hn : P.1 ≠ P.2.1 := by
    change (r i : ℝ) ≠ (r j : ℝ)
    exact_mod_cast ht.1
  let g : Tri ℝ → Fin n → ℝ := patch i j k (lift r)
  have gc : ContinuousAt g P :=
    (cont_patch (i:=i) (j:=j) (k:=k)).continuousAt.comp
      (continuousAt_const (y:=lift r) |>.prodMk_nhds continuousAt_id)
  have he : g P = lift r := patch_self (i:=i) (j:=j) (k:=k) (lift r)
  have hg : g ⁻¹' V ∈ 𝓝 P := gc.preimage_mem_nhds (by rwa [he])
  obtain ⟨U,hU,hb,hd,hs,ht',hk⟩ := move_triangle hp hn hg s
  refine ⟨g U,h.stir (U:=U) hr ht hb hd hs ht',hU,?_,?_⟩
  · have hku : g U k = U.2.2 := by simp [g,patch,h.ki,h.kj]
    rwa [hku]
  · intro l hli hlj hlk
    simp only [g,patch,hli,hlj,hlk,if_false]

private theorem insert_leaf {K : Finset (Fin n)} {f : Finset (Fin n → ℝ)}
    {x w : Fin n → ℝ} (hx : fresh K f x)
    (hw : w k ∉ K.image x ∪ f.image (fun z => z k))
    (he : ∀ l ∈ K, w l = x l) : fresh (insert k K) f w := by
  classical
  have hk (m : Fin n) (hm : m ∈ K) : w k ≠ w m := by
    intro h
    exact hw (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,hm,(h.trans (he m hm)).symm⟩))
  constructor
  · intro l hl m hm hne
    rcases Finset.mem_insert.mp hl with el | hl'
    · subst l
      rcases Finset.mem_insert.mp hm with em | hm'
      · exact False.elim (hne em.symm)
      exact hk m hm'
    rcases Finset.mem_insert.mp hm with em | hm'
    · subst m
      exact (hk l hl').symm
    rw [he l hl',he m hm']
    exact hx.1 l hl' m hm' hne
  intro l hl z hz
  rcases Finset.mem_insert.mp hl with el | hl'
  · subst l
    exact fun h => hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,h.symm⟩))
  rw [he l hl']
  exact hx.2 l hl' z hz

private theorem prepare_leaves (hij : i ≠ j) (hy : y ∈ cloud a b i j)
    {V : Set (Fin n → ℝ)} (ho : IsOpen V) (hyV : y ∈ V)
    (f : Finset (Fin n → ℝ)) (K : Finset (Fin n)) (hK : ∀ k ∈ K, k ≠ i ∧ k ≠ j) :
    ∃ x : Fin n → ℚ, level a b x ∧ tags i j x ∧ lift x ∈ V ∧ fresh K f (lift x) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    obtain ⟨_,hv,r,rfl,hr,ht⟩ := mem_closure_iff_nhds.mp hy V (ho.mem_nhds hyV)
    exact ⟨r,hr,ht,hv,by simp [fresh]⟩
  | @insert k K hk ih =>
    have hh (l : Fin n) (hl : l ∈ K) := hK l (Finset.mem_insert_of_mem hl)
    obtain ⟨r,hr,ht,hv,hf⟩ := ih hh
    obtain ⟨ki,kj⟩ := hK k (Finset.mem_insert_self _ _)
    have h3 : Three i j k := ⟨hij,ki,kj⟩
    obtain ⟨w,hw,hvw,hkw,he⟩ := h3.shift_leaf hr ht (ho.mem_nhds hv)
      (K.image (lift r) ∪ f.image (fun z => z k))
    have hfw : fresh (insert k K) f w := insert_leaf hf hkw (by
      intro l hl
      exact he l (hh l hl).1 (hh l hl).2 (fun e => hk (e ▸ hl)))
    have hh' : ∀ᶠ z in 𝓝 w, z ∈ V ∧ fresh (insert k K) f z :=
      Filter.Eventually.and (ho.mem_nhds hvw) (fresh_near hfw)
    obtain ⟨_,⟨hv',hf'⟩,z,rfl,hz,htz⟩ := mem_closure_iff_nhds.mp hw _ hh'
    exact ⟨z,hz,htz,hv',hf'⟩

theorem avoid (hn : 5 ≤ n) (hij : i ≠ j) (hy : y ∈ cloud a b i j)
    (U : Set (Fin n → ℝ)) (hU : U ∈ 𝓝 y) (f : Finset (Fin n → ℝ)) :
    ∃ x : Fin n → ℚ, level a b x ∧ Function.Injective x ∧ lift x ∈ U ∧ lift x ∉ f := by
  classical
  obtain ⟨V,hVU,ho,hyV⟩ := mem_nhds_iff.mp hU
  let K := Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j)
  have hm (k : Fin n) : k ∈ K ↔ k ≠ i ∧ k ≠ j := by simp [K]
  obtain ⟨x,hx,ht,hv,hf⟩ := prepare_leaves hij hy ho hyV f K (fun k => (hm k).mp)
  refine ⟨x,hx,?_,hVU hv,?_⟩
  · have hi (k : Fin n) (h : x k = x i) : k = i := by
      by_contra hki
      have hkj : k ≠ j := fun e => ht.1 (h.symm.trans (congrArg x e))
      exact (ht.2.2 k hki hkj).ne (congrArg v h.symm)
    have hj (k : Fin n) (h : x k = x j) : k = j := by
      by_contra hkj
      have hki : k ≠ i := fun e => ht.1 ((congrArg x e).symm.trans h)
      exact (ht.2.2 k hki hkj).ne (ht.2.1.trans (congrArg v h.symm))
    intro l m h
    by_contra hne
    have hl : l ∈ K := (hm l).mpr
      ⟨fun e => hne (e.trans (hi m (h.symm.trans (congrArg x e))).symm),
       fun e => hne (e.trans (hj m (h.symm.trans (congrArg x e))).symm)⟩
    have hlm : m ∈ K := (hm m).mpr
      ⟨fun e => hne ((hi l (h.trans (congrArg x e))).trans e.symm),
       fun e => hne ((hj l (h.trans (congrArg x e))).trans e.symm)⟩
    exact hf.1 l hl m hlm hne (congrArg (fun q : ℚ => (q : ℝ)) h)
  · obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    intro h
    exact hf.2 k ((hm k).mpr ⟨hki,hkj⟩) (lift x) h rfl

end
end ReciprocalSums.RationalRepresentation
