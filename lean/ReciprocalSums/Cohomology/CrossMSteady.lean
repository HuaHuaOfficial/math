import ReciprocalSums.Cohomology.CrossMFlare
import ReciprocalSums.Cohomology.CrossMPriced
import ReciprocalSums.PrincipalSeries.Steady


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Braid (damping damping_ne vanish_difference)
open ReciprocalSums.CrossPrime.Triad.Braid (PricedAt)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+Geom m₀ m₁}

structure Tracks (u:Ultrafilter I) (a:I→ℕ) (L:I→cutGroup χ→R) (g:I→cutGroup χ→R→+Geom m₀ m₁) : Prop where
  near : ∀ᶠ i in (u:Filter I), ∀ t, Loc (fun x => g i x t)
  capped : ∀ᶠ i in (u:Filter I), ∀ x t,(2:ℕ)^(a i) • g i x t=0
  law : ∀ᶠ i in (u:Filter I), ∀ x y t, g i (x*y) t = g i x t + move m₀ m₁ x (g i y (L i x*t))

def register (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (a:I→ℕ)
    (g:I→cutGroup χ→R→+Geom m₀ m₁) (z:World χ I R) : ReciprocalSums.EllipticCurves.Evaluation.V O :=
  residue U u a (fun i => g i (z.1 i) z.2)

theorem Tracks.staged {U:Axes (Geom m₀ m₁)} (h:Tracks u a L g) :
    register U u a g ∈ ReciprocalSums.CrossPrime.Triad.Shore.staged χ R u := by
  intro v
  let d : I → cutGroup χ → ReciprocalSums.EllipticCurves.Evaluation.V O := fun j x l => (ReciprocalSums.EllipticCurves.Inert.integral U (a j) (g j x v) l:O)
  have hd : ∀ᶠ j in (u:Filter I), Continuous (d j) := by
    filter_upwards [h.near] with j hj
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hj v x] with y hy
    dsimp only [d]
    rw [hy]
  refine ⟨fun j => if Continuous (d j) then d j else (fun _ => 0), ?_, ?_⟩
  · intro j
    dsimp only
    split
    · assumption
    · exact continuous_const
  · intro x
    have ht : Tendsto (fun j => d j (x j)) (u:Filter I) (𝓝 (register U u a g (x,v))) :=
      tendsto_pi_nhds.mpr fun l => toU u _
    exact ht.congr' (hd.mono fun _ hj => by simp only [hj,ite_true])

theorem Tracks.inside (h:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x)) :
    register U u a g ∈ envelope U u lam0 ∅ := by
  have hT (x:I→cutGroup χ) : ∀ᶠ i in (u:Filter I), ∀ t, (2:ℕ)^(a i) • g i (x i) t=0 :=
    h.capped.mono fun i hi => hi (x i)
  have hB (x:I→cutGroup χ) (z:I→R) :
      BoundedAt u a (fun j=>g j (x j) (z j)) :=
    (hT x).mono fun j hj=>hj (z j)
  refine ⟨fun x z w=>?_,fun x y z=>?_,by simp⟩
  · change residue U u a (fun i=>g i (x i) (z+w))=_
    simp only [map_add]
    exact residue_add U ha (hB x (fun _=>z)) (hB x (fun _=>w))
  · let b := fun j=>L j (x j)*z
    have h₀:Near u (fun _=>z) z:=fun _=>Eventually.of_forall fun _=>by rw [sub_self];exact dvd_zero _
    have h₁:Near u b (lam0 x*z):=(hl x).mul h₀
    have hact:BoundedAt u a (fun j=>move m₀ m₁ (x j) (g j (y j) (b j))):=by
      filter_upwards [hT y] with j hj
      rw [←map_nsmul,hj,map_zero]

    have hsum:BoundedAt u a (fun j => g j (x j) z + move m₀ m₁ (x j) (g j (y j) (b j))):=by
      filter_upwards [hT x,hact] with j hj hj'
      rw [smul_add,hj,hj',add_zero]
    unfold register
    rw [←h₁.unchanged U ha (fun j=>g j (y j)) (hT y),←residue_action U ha (hB y b) x,
      ←residue_add U ha (hB x (fun _=>z)) hact]
    apply (residue_iff U ha (hB (x*y) (fun _=>z)) hsum).mpr
    intro e
    filter_upwards [h.law] with j hj
    exact congrArg ((2:ℕ)^(a j-e) • ·) (hj (x j) (y j) z)


variable {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}

def around (h:I→cutGroup χ) (f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (w:World χ I R) : ReciprocalSums.EllipticCurves.Evaluation.V O :=
  f (w.1*h,w.2) - f w - f (h,w.2)

theorem around_staged (hf:f ∈ staged χ R u) (h:I→cutGroup χ) :
    around h f ∈ staged χ R u := by
  intro t
  obtain ⟨p,hp,ht⟩ := hf t
  refine ⟨fun i x => p i (x*h i) - p i x - p i (h i),?_,?_⟩
  · intro i
    exact (((hp i).comp (continuous_id.mul continuous_const)).sub (hp i)).sub continuous_const
  · intro x
    exact ((ht (x*h)).sub (ht x)).sub (ht h)

theorem around_inside (hf:f ∈ envelope U u lam0 ∅) (h:I→cutGroup χ) :
    around h f ∈ envelope U u lam0 ∅ := by
  refine ⟨fun x v w=>?_, fun x y v=>?_,by simp⟩
  · simp only [around,hf.1]
    abel
  · simp only [around,mul_assoc,hf.2.1 x,mulVec_sub]
    abel

def orientAt (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (h:I→cutGroup χ)
    (f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) : World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O :=
  let T := TateImage.limit u (overCut U χ) h
  (T+1).det • f + T.trace • around h f + around (h*h) f

theorem orientAt_staged (hf:f ∈ staged χ R u) (h:I→cutGroup χ) :
    orientAt U u h f ∈ staged χ R u := by
  unfold orientAt
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hf)
    (Submodule.smul_mem _ _ (around_staged hf h))) (around_staged hf (h*h))

theorem adj_diag (T:Matrix (Fin 2) (Fin 2) O) :
    (T+1).adjugate = T.trace • (1:Matrix (Fin 2) (Fin 2) O) + (1-T) := by
  rw [adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring

def offset (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (h:I→cutGroup χ) (f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) :
    R → ReciprocalSums.EllipticCurves.Evaluation.V O := fun v => (TateImage.limit u (overCut U χ) h+1).adjugate *ᵥ f (h,v)

theorem offset_value (hf:f ∈ envelope U u lam0 ∅)
    (h:I→cutGroup χ) (hh:lam0 h = -1) (v:R) :
    offset U u h f v = (TateImage.limit u (overCut U χ) h).trace • f (h,v) + f (h*h,v) := by
  have hz : f (h,0) = 0 := by simpa using (hf.1 h 0 0).symm
  have hb : f (h,-v) = -f (h,v) := eq_neg_of_add_eq_zero_left
    (by rw [← hf.1 h,neg_add_cancel,hz])
  rw [offset,adj_diag,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      hf.2.1 h h,hh,neg_one_mul,hb,Matrix.mulVec_neg,sub_eq_add_neg]

theorem orientAt_value (hf:f ∈ envelope U u lam0 ∅)
    (h:I→cutGroup χ) (hh:lam0 h = -1) (x:I→cutGroup χ) (v:R) :
    orientAt U u h f (x,v) =
      (TateImage.limit u (overCut U χ) h+1).det • f (x,v) +
      (TateImage.limit u (overCut U χ) x *ᵥ offset U u h f (lam0 x*v) - offset U u h f v) := by
  simp only [orientAt,Pi.add_apply,Pi.smul_apply,around,hf.2.1 x,offset_value hf h hh,
    Matrix.mulVec_add,Matrix.mulVec_smul,smul_sub,smul_add]
  abel

theorem orientAt_inside (hf:f ∈ envelope U u lam0 ∅) (h:I→cutGroup χ) (hh:lam0 h = -1) :
    orientAt U u h f ∈ envelope U u lam0 {h} := by
  have hmem : orientAt U u h f ∈ envelope U u lam0 ∅ := by
    unfold orientAt
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hf)
      (Submodule.smul_mem _ _ (around_inside hf h))) (around_inside hf (h*h))
  refine ⟨hmem.1,hmem.2.1,?_⟩
  rintro x hx v
  rw [Set.mem_singleton_iff.mp hx,orientAt_value hf h hh,hh,neg_one_mul]
  have hneg : offset U u h f (-v) = -offset U u h f v := by
    have hz : f (h,0) = 0 := by simpa using (hf.1 h 0 0).symm
    have hb : f (h,-v) = -f (h,v) := eq_neg_of_add_eq_zero_left
      (by rw [← hf.1 h,neg_add_cancel,hz])
    rw [offset,offset,hb,mulVec_neg]
  let T := TateImage.limit u (overCut U χ) h
  have e : (T+1) *ᵥ offset U u h f v = (T+1).det • f (h,v) := by
    change (T+1) *ᵥ ((T+1).adjugate *ᵥ f (h,v)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [hneg,Matrix.mulVec_neg,← e,Matrix.add_mulVec,Matrix.one_mulVec]
  abel


variable {H:Type} [Nonempty H]

lemma all_lines (u:Ultrafilter I) (P:I→H→Prop)
    (h:∀x:I→H,∀ᶠ i in (u:Filter I),P i (x i)) :
    ∀ᶠ i in (u:Filter I),∀t:H,P i t := by
  classical
  have hs : ∀i,∃t:H,P i t → ∀v:H,P i v := by
    intro i
    by_cases hm : ∀v:H,P i v
    · exact ⟨Classical.arbitrary H,fun _ => hm⟩
    obtain ⟨v,hv⟩:=not_forall.mp hm
    exact ⟨v,fun h' => (hv h').elim⟩
  choose x hx using hs
  exact (h x).mono hx

open scoped ReciprocalSums.DescentCohomology.Bank in
lemma by_columns (B:Module.Basis J O R) (v w:R→+Geom m₀ m₁) (b:ℕ)
    (hv:∀t,(2:ℕ)^b • v t=0) (hw:∀t,(2:ℕ)^b • w t=0) (h:∀j,v (B j)=w (B j)) :
    ∀t,v t=w t := by
  have e : v = w := by
    apply fee_linear_inj v w hv hw
    apply B.ext
    exact fun j => Subtype.ext (h j)
  rw [e]; exact fun _ => rfl

def LocalTest (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (a:I→ℕ) (L:I→cutGroup χ→R)
    (g:I→cutGroup χ→R→+Geom m₀ m₁) (loc:H→cutGroup χ) (c:R) (w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O) :=
  ∀b:ℕ,∀ᶠ i in (u:Filter I),∀σ:H,∀ t:R,
    (2:ℕ)^(a i-b) • g i (loc σ) (c*t) =
      move m₀ m₁ (loc σ) (slot U b (w (L i (loc σ)*t))) - slot U b (w t)

theorem Tracks.test (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:H→cutGroup χ) (c:R) (w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O)
    (hb:∀ z:I→H,∀ t:R,
        register U u a g (loc ∘ z,c*t) =
          TateImage.limit u (overCut U χ) (loc ∘ z) *ᵥ w (lam0 (loc ∘ z)*t) - w t) :
    LocalTest U u a L g loc c w := by
  intro b
  refine all_lines u _ ?_
  intro z
  let x := loc ∘ z
  have hh (t:R) : ∀ᶠ i in (u:Filter I),
      (2:ℕ)^(a i-b) • g i (x i) (c*t) =
        move m₀ m₁ (x i) (slot U b (w (L i (x i)*t))) - slot U b (w t) := by
    have hT : BoundedAt u a (fun i => g i (x i) (c*t)) :=
      tr.capped.mono fun i hi => hi (x i) (c*t)
    filter_upwards [residue_event U ha hT b,slot_motion (u:=u) U b x (w (lam0 x*t)),hl x b]
      with i he hσ hi
    have hi' : slot U b (w (L i (x i)*t)) = slot U b (w (lam0 x*t)) :=
      vanish_difference ((slot U b).comp w) (fun _ => slot_tors U b _)
        (by rw [←sub_mul]; exact dvd_mul_of_dvd_left hi t)
    change slot U b (register U u a g (loc ∘ z,c*t)) = _ at he
    rw [← he,hb,map_sub,hσ,hi']
  filter_upwards [ha.eventually (eventually_ge_atTop b),tr.capped,eventually_all.mpr
    (fun j:J=>hh (B j))] with i hi ht hw
  let v : R→+Geom m₀ m₁ := (2:ℕ)^(a i-b) • ((g i (x i)).comp (AddMonoidHom.mulLeft c))
  let r : R→+Geom m₀ m₁ := (slot U b).comp w
  let v' : R→+Geom m₀ m₁ := (move m₀ m₁ (x i)).comp (r.comp (AddMonoidHom.mulLeft (L i (x i)))) - r
  refine by_columns B v v' b ?_ ?_ hw
  · intro t
    change (2:ℕ)^b • ((2:ℕ)^(a i-b) • g i (x i) (c*t)) = 0
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hi,ht]
  · intro t
    change (2:ℕ)^b • (move m₀ m₁ (x i) (slot U b (w (L i (x i)*t))) - slot U b (w t)) = 0
    rw [smul_sub,←map_nsmul,slot_tors,slot_tors,map_zero,sub_zero]


def rebate (U:Axes (Geom m₀ m₁)) (u:Ultrafilter I) (h:I→cutGroup χ)
    (f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) (hf:f∈envelope U u lam0 ∅) (c:R) : R→+ReciprocalSums.EllipticCurves.Evaluation.V O :=
  AddMonoidHom.mk' (fun t => -offset U u h f (c*t)) (fun v w => by
    rw [mul_add,offset,offset,offset,hf.1,Matrix.mulVec_add,neg_add])

theorem Tracks.refund (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:H→cutGroup χ) (c:R)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (hb:∀ z:I→H,∀t:R,orientAt U u h (register U u a g) (loc ∘ z,c*t) = 0) :
    LocalTest U u a L g loc ((TateImage.limit u (overCut U χ) h+1).det • c)
      (rebate U u h _ (tr.inside ha hl) c) := by
  have hi := tr.inside (U:=U) ha hl
  apply tr.test ha hl B
  intro z t
  have h₀ := hb z t
  rw [orientAt_value hi h hh] at h₀
  let F:R→+ReciprocalSums.EllipticCurves.Evaluation.V O := AddMonoidHom.mk' (fun v => register U u a g (loc ∘ z,v))
    (hi.1 (loc ∘ z))
  have hF (r:O) : register U u a g (loc ∘ z,r • (c*t)) =
      r • register U u a g (loc ∘ z,c*t) := scalars U F r (c*t)
  rw [smul_mul_assoc,hF,eq_neg_of_add_eq_zero_left h₀]
  change _ = _ *ᵥ (-offset U u h _ (c * (lam0 (loc ∘ z) * t))) - (-offset U u h _ (c*t))
  rw [mul_left_comm c,Matrix.mulVec_neg]
  abel

variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ} {F:cutField χ→+*k₂}

theorem Tracks.balance (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:G₂→cutGroup χ)
    (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {n:ℕ} {z:R} (hp:∀ᶠ i in (u:Filter I),PricedAt n (a i) z loc (L i) (g i))
    (hα:m₀≠0) (hm:m₁≠0) (h₁:m₀≠m₁)
    (h:I→cutGroup χ) (hh:lam0 (h*h) = -1)
    (c:R) (hb:∀ x ∈ strictSet A u F,∀t:R,orientAt U u (h*h) (register U u a g) (x,c*t)=0) :
    c*z=0 := by
  letI : Module.Free O R := Module.Free.of_basis B
  let y := h*h
  let δ := (TateImage.limit u (overCut U χ) y + 1).det
  have hδ : δ ≠ 0 := by
    intro hdet
    obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he
    exact hw (square_kernel U hα hm h₁ h w (eq_neg_of_add_eq_zero_left he))
  let w := rebate U u y _ (tr.inside ha hl) c
  have ht : LocalTest U u a L g loc (δ • c) w := tr.refund ha hl B loc c y hh
    (fun v => hb (loc ∘ v) (Eventually.of_forall fun i=>⟨v i,hloc _⟩))
  let v := damping n • ((δ • c)*z)
  have hx : Near u (fun _ => v) (0:R) := by
    intro d
    filter_upwards [ha.eventually (eventually_ge_atTop d),hp,ht d] with i hi hc hw
    rw [sub_zero]
    exact hc d hi _ ((slot U d).comp w) (fun t => slot_tors U d _) hw
  have hy : Near u (fun _ => v) v := fun _ =>
    Eventually.of_forall fun _ => by rw [sub_self]; exact dvd_zero _
  have he : damping n • ((δ • c)*z) = 0 := hy.unique B hx
  rw [smul_mul_assoc] at he
  exact (smul_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (damping_ne n))).resolve_left hδ


end ReciprocalSums.CrossPrime.Triad.Shore
end
