import ReciprocalSums.Cohomology.CrossMRowOld
import ReciprocalSums.Cohomology.CrossMLoomFixed
import ReciprocalSums.Cohomology.CrossMRowMixed


/-! All old switches and the moving prime incur the same fixed factor two
on the TOTAL row, independent of the length of the history. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (fall_repr push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ} {p n L ℓ e r:ℕ} {γ τ δ ξx:GI}
    {I R J:Type} [Fintype J] [AddCommGroup I] [CommRing R] [Algebra O R]
    {X Y:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} {a:I→R} {b:GI→I}
    (M:Dial J R) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem old_reverse [Fact ℓ.Prime] (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ) (he:e≤n)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b) (hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a b e Y)
    (hξx:ξx∉cutGroup χ) (v:R)
    (hquiet:∀g,AtInertia ℓ g→b g=0)
    (hfix:∀g,AtInertia ℓ g→∀P:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g P=P)
    (hx₀:∀w,X (γ^2) w=0) (hy₀:∀w,Y (γ^2) w=0)
    (z:GI) : Split (decomp (cutGroup χ) (site ℓ) z) (2^e)
      (localValue (site ℓ) z (cup M hα hm hl e a b ((2:ℕ) • X) (shiftBy v (against ξx Y)))):=by
  obtain ⟨Q,hQ,hpQ,hf⟩:=haux.frob
  have h₂:¬ℓ∣2:=Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ:¬ℓ∣p:=Nat.not_dvd_of_pos_of_lt hp haux.past
  have hγ:γ∉cutGroup χ:=by
    change χ γ≠1
    rw [haux.sign]
    decide
  have hi (g:GI) (hg:InQ Q g) : AtInertia ℓ g:=⟨Q,hQ,hpQ,hg⟩
  have ht:ReciprocalSums.DescentCohomology.Weave.TraceAt ℓ Q χ γ:=⟨hf,hγ,fun g hg=>inside_cut hχ h₂ hₚ (hi _ hg)⟩
  have hv:=hanti.square hb hp hχ haux.sign
  exact orthogonal_old M hα hm hl ht h₂ ha hb hx ((hy.negative_at hanti hξx).translated v)
    hv (fun g hg=>hquiet _ (hi _ hg)) (fun _ h=>fixes_square haux he h)
    (fun g hg=>hfix _ (hi _ hg)) hx₀
    (hy.reverse_old hξx hγ ha hb hv (fun _ h=>fixes_square haux he h) hy₀ v) z

variable {x y:GI} {C D:ℕ} {old:Finset ℕ} {quiet:Set GI}

theorem Prepaid.finish [Fact r.Prime] (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b) (hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ b)
    (hy:Thread (cutGroup χ) a b e Y) (hξx:ξx∉cutGroup χ) (v:R)
    (h:Prepaid M hα hm hl χ a b ℓ e C D x y (insert r old) quiet (shiftBy v (against ξx Y)) X)
    (hmv:∀z:GI,Split (decomp (cutGroup χ) (site r) z) (2^e)
      (localValue (site r) z (cup M hα hm hl e a b ((2:ℕ) • X) (shiftBy v (against ξx Y)))))
    (hquiet:∀q∈old,∀g,AtInertia q g→b g=0)
    (hfix:∀q∈old,∀g,AtInertia q g→∀P:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g P=P)
    (hh:∀q∈old,∃γ' n' L',ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n' L' q γ' ∧ e≤n' ∧
      (∀w,X (γ'^2) w=0) ∧ (∀w,Y (γ'^2) w=0)) :
    OtherOdd χ ℓ (2^e) (cup M hα hm hl e a b ((2:ℕ) • X) (shiftBy v (against ξx Y))) := by
  have hy':=(hy.negative_at hanti hξx).translated v
  intro q hq hne hn z
  by_cases hqr:q=r
  · subst q
    exact hmv z
  by_cases hq':q∈old
  · obtain ⟨γ',n',L',haux,he,hf,hg⟩:=hh q hq'
    exact old_reverse M hα hm hl hp hχ haux he ha hb hanti h.live hy hξx v
      (hquiet _ hq') (hfix _ hq') hf hg z
  have hqo:q∉insert r old:=by simp only [Finset.mem_insert,not_or];exact ⟨hqr,hq'⟩
  exact mul_split M hα hm hl h.live hy' (fun _ hg=>hg) (h.away q hn hne hqo z) 2

end ReciprocalSums.CrossPrime.Triad.Weave
end

/-! A single finite payment on the left, including every previous transverse.
The generator set may contain both strict and earlier derivative classes.
Old Frobenius constraints are imposed only after addition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (fall_repr push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ} {p n L ℓ e r:ℕ} {γ τ δ:GI}
    {I R J:Type} [Fintype J] [AddCommGroup I] [CommRing R] [Algebra O R]
    {Y:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} {a:I→R} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ] [Fact r.Prime]
    (M:Dial J R) (hα:α≠0) (hm:β≠0) (hl:α≠β)
variable {x y:GI} {P C D:ℕ} {old:Finset ℕ}

theorem combined (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b) (hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ b)
    (hy:Thread (cutGroup χ) a b e Y) (v:R)
    (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hne:χ x≠χ y)
    (hquiet:∀q∈insert ℓ old,∀g,AtInertia q g→b g=0)
    (hfix:∀q∈insert ℓ old,∀g,AtInertia q g→∀Z:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • Z=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g Z=Z)
    {T:Set (cutGroup χ→R→+ReciprocalSums.CrossPrime.Triad.Geom α β)}
    (hT:∀z∈T,∃X:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β,(∀g:cutGroup χ,X g.val=P • z g) ∧
      Prepaid M hα hm hl χ a b ℓ e C D x y (insert r old) {g|InQ Q g} (shiftBy v (against γ Y)) X)
    (hmv:∀X:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β,Thread (cutGroup χ) a b e X→∀z:GI,
      Split (decomp (cutGroup χ) (site r) z) (2^e)
        (localValue (site r) z (cup M hα hm hl e a b ((2:ℕ) • X) (shiftBy v (against γ Y)))))
    {w:cutGroup χ→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} (hw:w∈AddSubmonoid.closure T)
    (hh:∀q∈old,∃γ' n' L',ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n' L' q γ' ∧ e≤n' ∧
      (∀t,w (ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ') t=0) ∧ (∀t,Y (γ'^2) t=0)) :
    (∏j,pairing hα hm hl e ((C*D*2*P) • w (ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ) (M.b j))
      (-G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (Y τ (v*M.c j))))=1 := by
  have hγ:γ∉cutGroup χ:=by
    change χ γ≠1
    rw [haux.sign]
    decide
  have hy':=(hy.negative_at hanti hγ).translated v
  obtain ⟨X,hX,H⟩:=collect_rows M hα hm hl ht hy' hT hw
  have hL:=Finset.mem_insert_self ℓ old
  have hodd:=Prepaid.finish M hα hm hl hp hχ ha hb hanti hy hγ v H (hmv _ H.live)
    (fun q hq=>hquiet q (mem_insert_of_mem hq))
    (fun q hq=>hfix q (mem_insert_of_mem hq))
    (fun q hq=>by
      obtain ⟨g,N,L',hg,hN,h₁,h₂⟩:=hh q hq
      refine ⟨g,N,L',hg,hN,fun t=>?_,h₂⟩
      change X (ReciprocalSums.EllipticCurves.TateImage.squareAt χ g).val t=0
      rw [hX,AddMonoidHom.nsmul_apply,h₁,nsmul_zero])

  have hp₂:=finite_switch M hα hm hl hp hχ haux hf hτ he ha hb hanti
    (H.live.multiplied 2) hy (hanti.square hb hp hχ haux.sign)
    (fun g hg t=>by rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,H.unram _ hg,nsmul_zero])
    (fun g hg=>hquiet _ hL _ ⟨Q,inferInstance,inferInstance,hg⟩)
    (fun g hg=>hfix _ hL _ ⟨Q,inferInstance,inferInstance,hg⟩)
    v (C:=C) (D:=D) ht hne
    (by rw [smul_comm C (2:ℕ) X]
        exact mul_split M hα hm hl (H.live.multiplied C) hy' (fun g _=>both χ y ht x g) H.left 2)
    (by rw [smul_comm D (2:ℕ) X]
        exact mul_split M hα hm hl (H.live.multiplied D) hy' (fun g _=>ht g) H.right 2) hodd
  have hv : X (γ^2) = P • w (ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ):=hX (ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ)
  simpa only [Pi.smul_apply,AddMonoidHom.nsmul_apply,hv,←mul_smul,Nat.mul_assoc] using hp₂
end ReciprocalSums.CrossPrime.Triad.Weave
end

/-! Consume the actual finite rows along a single ultrafilter. The two
prices are fixed *before* varying the precision, while the auxiliary
place, addresses, finite representative and payment witnesses may vary.
The total row, not the individual generators, has to vanish on the old
Frobenius list. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (fall_repr push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Module ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves.Evaluation Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ}
    {I J:Type} [Fintype J] {δ:GI} {u:Ultrafilter I}
    {n k r s : ℕ} {fibre : ArithmeticFiber n} (L : Lens fibre)
    (M : Dial J (L.space s)) (hα:α≠0) (hm:β≠0) (hl:α≠β)

/-- Data in one actual arithmetic fibre. No inequality on the rank
or mixed product is included among the fields. -/
def Flight (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (χ:Quad ℚ) (δ:GI) (p:ℕ)
    (T:Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β))
    (D₀:Finset (I→cutGroup χ)) (i:I) (g:cutGroup χ)
    (e C D P Q₀:ℕ) (v:L.space s) (w:L.space s→ReciprocalSums.EllipticCurves.Evaluation.V O) : Prop :=
  ∃(A:Type) (_:AddCommGroup A) (a:A→L.space s) (b:GI→A)
    (ℓ t N q:ℕ) (_:Fact ℓ.Prime) (_:Fact q.Prime)
    (γ τ x y:GI) (Q:Ideal ZI) (_:Q.IsPrime) (_:CharP (ZI ⧸ Q) ℓ)
    (old:Finset ℕ) (Y:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β),
    ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p t N ℓ γ ∧ e≤t ∧
    (∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ) ∧
    InQ Q τ ∧ ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ=g ∧
    Wave e a ∧ ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b ∧ ReciprocalSums.DescentCohomology.Braid.Reflects χ b ∧
    Thread (cutGroup χ) a b e Y ∧ (∀x',twistedRes dyad y x'∈cutGroup χ) ∧ χ x≠χ y ∧
    (∀q'∈insert ℓ old,∀g',AtInertia q' g'→b g'=0) ∧
    (∀q'∈insert ℓ old,∀g',AtInertia q' g'→∀Z:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • Z=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g' Z=Z) ∧
    (∀z∈T,∃X:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β,(∀g':cutGroup χ,X g'.val=P • z g') ∧
      Prepaid M hα hm hl χ a b ℓ e C D x y (insert q old) {g|InQ Q g} (shiftBy v (against γ Y)) X) ∧
    (∀X:GI→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β,Thread (cutGroup χ) a b e X→∀z:GI,
      Split (decomp (cutGroup χ) (site q) z) (2^e)
        (localValue (site q) z (cup M hα hm hl e a b ((2:ℕ) • X) (shiftBy v (against γ Y))))) ∧
    (∀q'∈old,∃γ' t' N',ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p t' N' q' γ' ∧ e≤t' ∧
      (∃x'∈D₀,x' i=ReciprocalSums.EllipticCurves.TateImage.squareAt χ γ') ∧ (∀w',Y (γ'^2) w'=0)) ∧
    ∀j,Y τ (v*M.c j)=Q₀ • ReciprocalSums.CrossPrime.Triad.Shore.slot U e (w (v*M.c j))


theorem Flight.use {p:ℕ} (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    {T:Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β)}
    {D₀:Finset (I→cutGroup χ)} {i:I} {g:cutGroup χ}
    {e C D P Q₀:ℕ} {v:L.space s} {w:L.space s→ReciprocalSums.EllipticCurves.Evaluation.V O}
    (h:Flight L M hα hm hl U χ δ p T D₀ i g e C D P Q₀ v w)
    {l:cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β} (hlc:l∈AddSubmonoid.closure T)
    (hold:∀x∈D₀,∀t,l (x i) t=0) :
    (∏j,pairing hα hm hl e ((C*D*2*P) • l g (M.b j))
      (-G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (Q₀ • ReciprocalSums.CrossPrime.Triad.Shore.slot U e (w (v*M.c j)))))=1:=by
  obtain ⟨A,hA,a,b,ℓ,t,N,q,hℓ,hq,γ,τ,x,y,Q,hQ,hpQ,old,Y,haux,he,hf,hτ,hg,ha,hb,hanti,
    hy,ht,hne,hquiet,hfix,hT,hmv,h₀,h₁⟩:=h
  have hh:=combined M hα hm hl hp hχ haux hf hτ he ha hb hanti hy v ht hne hquiet hfix hT hmv hlc (by
    intro q' hq'
    obtain ⟨γ',t',N',haux',he',⟨x',hx',hg'⟩,hz⟩:=h₀ q' hq'
    exact ⟨γ',t',N',haux',he',by rw [←hg'];exact hold x' hx',hz⟩)
  refine Eq.trans (prod_congr rfl (fun j _=>?_)) hh
  rw [hg,h₁]

theorem closure_tors {e:ℕ} {T:Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β)}
    (h:∀z∈T,∀x v,(2:ℕ)^e • z x v=0) :
    ∀z∈AddSubmonoid.closure T,∀x v,(2:ℕ)^e • z x v=0 := by
  intro z hz
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz => exact h z hz
  | zero => intro x v; simp
  | add y z _ _ hy hz =>
    intro x v
    rw [Pi.add_apply,AddMonoidHom.add_apply,nsmul_add,hy,hz,add_zero]

theorem from_meets (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) (u:Ultrafilter I)
    {p:ℕ} (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hr:r ≤ s) (hs:s≤k) (hD:0<L.test.natDegree)
    (Y:Submodule O (World χ I (L.space k) → ReciprocalSums.EllipticCurves.Evaluation.V O)) (g:I→cutGroup χ)
    (he:∀f∈Y,∀ x a b,f (x,a+b) = f (x,a) + f (x,b))
    (hk:∀f∈Y,∀ x a,f (x,tick L k ^ r * a) = 0)
    (w:L.space k → ReciprocalSums.EllipticCurves.Evaluation.V O) (hw:∀a b, w (a+b)=w a+w b)
    (hz:∀a,w (tick L k ^ s * a)=0)
    (W:L.space k →ₗ[O] (L.space k → ReciprocalSums.EllipticCurves.Evaluation.V O)) (hW:∀a b,W a b=w (a*b))
    (hread:r*(2^n*L.test.natDegree)≤finrank O (LinearMap.range W))
    (hfamily:∀ v:L.space s, ∃C D P Q₀:ℕ, 0<C ∧ 0<D ∧ 0<P ∧ 0<Q₀ ∧ ∀e:ℕ,
      ∃(T:I→Set (cutGroup χ→L.space s→+ReciprocalSums.CrossPrime.Triad.Geom α β)) (D₀:Finset (I→cutGroup χ)),
      Y ≤ ReciprocalSums.CrossPrime.Triad.Shore.Meets U u (L.fall hs) e (fun i=>AddSubmonoid.closure (T i)) ∧
      (∀f∈Y,∀x∈D₀,∀t,f (x,t)=0) ∧
      (∀ᶠ i in (u:Filter I),∀z∈T i,∀x v,(2:ℕ)^e • z x v=0) ∧
      (∀ᶠ i in (u:Filter I),Flight L M hα hm hl U χ δ p (T i) D₀ i (g i) e C D P Q₀ v
        (fun t=>w (reprLow L hs t)))) :
    finrank O (Y.map (ReciprocalSums.DescentCohomology.Shore.readAt g)) ≤ s*(2^n*L.test.natDegree) := by
  apply mixed_bound L M hα hm hl U δ hr hs hD Y g he hk w hw hz W hW hread
  intro f hf v
  obtain ⟨C,D,P,Q₀,hC,hD',hP,hQ,hh⟩:=hfamily v
  refine ⟨C*D*2*P,Q₀,by positivity,hQ,?_⟩
  intro e
  obtain ⟨T,D₀,hmeet,hzero,hcap,hsites⟩:=hh e
  obtain ⟨B⟩:=L.register k
  have hcap' := hcap.mono (fun i hi=>closure_tors L hi)
  have hsim:=ReciprocalSums.CrossPrime.Triad.Shore.Meets.old (hmeet hf) hcap' B (L.fall_surj hs) (he _ hf) D₀ (hzero _ hf) g
  obtain ⟨i,⟨l,hlc,hz',heq⟩,hflight⟩:=(hsim.and hsites).exists
  have hx:=Flight.use L M hα hm hl hp hχ hflight hlc hz'
  refine Eq.trans (prod_congr rfl (fun j _=>?_)) hx
  rw [heq,fall_repr]

end ReciprocalSums.CrossPrime.Triad.Weave
end
