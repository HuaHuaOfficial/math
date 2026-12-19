import ReciprocalSums.LevelStructures.CrossKActual
import ReciprocalSums.PrimeSelection.CrossPSetup
import ReciprocalSums.WeilPairing.Skew
import ReciprocalSums.WeilPairing.Twist
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open ReciprocalSums.WeilPairing.Descent (Split Cycle Core dyadic_core)
open ReciprocalSums.WeilPairing (Symbols UnitsAdd push times_nat twistedMap)
open ReciprocalSums.WeilPairing.Clock (Fit Dual headStep turn turn_zero turn_step turn_period turn_add loc_sum)
open Artin (act act_zero act_add act_one)

variable {K:Type} [Field K] [CharZero K] {α β:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {n e a b:ℕ}
variable {x y z:ℕ→Geom α β} {C D:Row α β}
variable (hα:α≠0) (hm:β≠0) (hl:α≠β)

def form (n e:ℕ) (x y:ℕ→Geom α β):UnitsAdd (Ω K):=
  ∑j∈range n,Additive.ofMul (pairing hα hm hl e (x j) (y (n-1-j)))

lemma form_root (hx:Fit n e x) (hy:Fit n e y) :
    ((2:ℕ)^e) • form hα hm hl n e x y=0:=by
  apply Additive.toMul.injective
  rw [times_nat,form,toMul_sum,← Finset.prod_pow]
  change ∏ j∈range n, (pairing hα hm hl e (x j) (y (n-1-j)))^((2:ℕ)^e)=1
  exact prod_eq_one fun j _=>root hα hm hl (hx.kill j) (hy.kill (n-1-j))

lemma form_left (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hα hm hl n e (x+y) z=form hα hm hl n e x z+form hα hm hl n e y z:=by
  unfold form
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (bi_left hα hm hl (hx.kill j) (hy.kill j) (hz.kill (n-1-j)))

lemma form_right (hx:Fit n e x) (hy:Fit n e y) (hz:Fit n e z) :
    form hα hm hl n e x (y+z)=form hα hm hl n e x y+form hα hm hl n e x z:=by
  unfold form
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (bi_right hα hm hl (hx.kill j) (hy.kill (n-1-j)) (hz.kill (n-1-j)))

lemma form_flip (hx:Fit n e x) (hy:Fit n e y) :
    form hα hm hl n e (headStep x) y=form hα hm hl n e x (headStep y):=by
  let f (k:ℕ) := Additive.ofMul (pairing hα hm hl e (x k) (y (n-k)))
  have ef (k:ℕ) (h:x k=0 ∨ y (n-k)=0):f k=0:=by
    unfold f
    rcases h with h|h
    · rw [h,pairing_flip,pairing,Symbols.at_null];rfl
    rw [h,pairing,Symbols.at_null];rfl
  have hz:f 0=0:=ef _ (Or.inr (hy.tail _ (by omega)))
  have hn:f n=0:=ef _ (Or.inl (hx.tail _ le_rfl))
  have he:∑j∈range n,f (j+1)=∑j∈range n,f j:=by
    have h:=(sum_range_succ' f n).symm.trans (sum_range_succ f n)
    simpa only [hz,hn,add_zero] using h
  unfold form
  calc
    _=∑j∈range n,f (j+1):=by
      refine sum_congr rfl fun j _=>?_
      unfold f headStep
      rw [show n-1-j=n-(j+1) by omega]
    _=∑j∈range n,f j:=he
    _= _:=by
      refine sum_congr rfl fun j h=>?_
      have hj:=mem_range.mp h
      unfold f headStep
      rw [show n-1-j+1=n-j by omega]

theorem adjoint (hx:Fit n e x) (hy:Fit n e y) (a:ℕ) :
    form hα hm hl n e (turn n a x) y=form hα hm hl n e x (turn n a y):=by
  induction a generalizing y with
  | zero=>rw [turn_zero hx,turn_zero hy]
  | succ a ih=>
    rw [turn_step hx,turn_step hy,form_left hα hm hl (hx.turn a) (hx.turn a).headStep hy,
      form_right hα hm hl hx (hy.turn a) (hy.turn a).headStep,
      form_flip hα hm hl (hx.turn a) hy,ih hy,ih hy.headStep]
    have eq:turn n a (headStep y)=headStep (turn n a y):=by
      funext j
      unfold turn headStep
      refine sum_congr rfl fun l _=>?_
      rw [show j+l+1=j+1+l by omega]
    rw [eq]

theorem opposite_form (hx:Fit n e x) (hy:Fit n e y) (h:(2:ℕ)^(e+n)∣a+b) :
    form hα hm hl n e (turn n a x) (turn n b y)=form hα hm hl n e x y:=by
  rw [adjoint hα hm hl hx (hy.turn b),←turn_add hy,turn_period hy h]

lemma form_twist (g:Γ K) (n e:ℕ) (x y:ℕ→Geom α β) :
    form hα hm hl n e (twist g x) (twist g y)=push g (form hα hm hl n e x y):=by
  unfold form
  rw [map_sum]
  exact sum_congr rfl fun j _=>congrArg Additive.ofMul
    (equivariant hα hm hl g e (x j) (y (n-1-j))).symm

theorem covariant (h:Dual H t s n e) {g:Γ K} (hg:g∈H) (hx:Fit n e x) (hy:Fit n e y) :
    form hα hm hl n e (skew α β t n g x) (skew α β s n g y)=push g (form hα hm hl n e x y):=by
  rw [skew_turn,skew_turn,opposite_form hα hm hl (fit_twist hx g) (fit_twist hy g) (h.opp g hg),form_twist]

section
variable {X:Type} [TopologicalSpace X]
lemma loc_form {x y:X→ℕ→Geom α β} (hx:∀i,Loc (fun a=>x a i))
    (hy:∀i,Loc (fun a=>y a i)) (n e:ℕ) :
    Loc (fun a=>form hα hm hl n e (x a) (y a)):=by
  refine loc_sum n (fun j a=>Additive.ofMul (pairing hα hm hl e (x a j) (y a (n-1-j)))) ?_
  intro j a
  filter_upwards [hx j a,hy (n-1-j) a] with b u v
  rw [u,v]

end

def mix (s:Γ K→ℕ) (n e:ℕ) (C D:Row α β) (g h:Γ K) :=
  (form hα hm hl n e (C g) (skew α β s n g (D h))).toMul

theorem mix_prod (s:Γ K→ℕ) (n e:ℕ) (C D:Row α β) (g h:Γ K) :
    mix hα hm hl s n e C D g h=
      ∏ j∈range n,pairing hα hm hl e (C g j) (skew α β s n g (D h) (n-1-j)):=by
  rw [mix,form,toMul_sum]
  rfl

theorem mix_cycle (hs:Dual H t s n e) (hc:Ready H t n e C) (hd:Ready H s n e D) :
    Cycle H (2^e) (mix hα hm hl s n e C D):=by
  refine ⟨?_,fun g hg f hf=>⟨?_,fun k hk=>?_⟩⟩
  · have h:=loc_form hα hm hl (x:=fun p:Γ K×Γ K=>C p.1)
      (y:=fun p=>skew α β s n p.1 (D p.2))
      (fun j=>(hc.loc j).pre continuous_fst)
      (loc_skew (f:=fun p=>D p.2) continuous_fst hs.loc
        (fun j=>(hd.loc j).pre continuous_snd) n) n e
    exact fun p=>(h p).mono fun q z=>congrArg Additive.toMul z
  · rw [mix,←times_nat,form_root hα hm hl (hc.support g hg) (fit_skewed (hd.support f hf) _ _)]
    rfl
  let X:=skew α β s n f (D k)
  have hX:Fit n e X:=fit_skewed (hd.support k hk) _ _
  change (form hα hm hl n e (C g) (skew α β s n g (D f))+
    form hα hm hl n e (C (g*f)) (skew α β s n (g*f) (D k))).toMul=
    (push g (form hα hm hl n e (C f) X)+form hα hm hl n e (C g) (skew α β s n g (D (f*k)))).toMul
  apply congrArg Additive.toMul
  rw [hc.law g hg f hf,hd.law f hf k hk,map_add,
    dual_multiply hs hg hf (hd.support k hk)]
  change form hα hm hl n e (C g) (skew α β s n g (D f))+
    form hα hm hl n e (skew α β t n g (C f)+C g) (skew α β s n g X)=
    push g (form hα hm hl n e (C f) X)+
      form hα hm hl n e (C g) (skew α β s n g X+skew α β s n g (D f))
  rw [form_left hα hm hl (fit_skewed (hc.support f hf) _ _) (hc.support g hg) (fit_skewed hX _ _),
    form_right hα hm hl (hc.support g hg) (fit_skewed hX _ _) (fit_skewed (hd.support f hf) _ _),
    covariant hα hm hl hs hg (hc.support f hf) hX]
  ac_rfl

lemma Ready.double (hc:Ready H t n (e+1) C) :
    Ready H t n e (fun g=>(2:ℕ) • C g):=by
  refine ⟨fun g hg=>⟨fun j hj=>?_,fun j=>?_⟩,?_,?_⟩
  · change (2:ℕ) • C g j=0
    rw [(hc.support g hg).tail j hj,nsmul_zero]
  · change ((2:ℕ)^e) • ((2:ℕ) • C g j)=0
    rw [←mul_smul,←pow_succ]
    exact (hc.support g hg).kill j
  · intro j g
    exact (hc.loc j g).mono fun h he=>congrArg (fun P:Geom α β=>(2:ℕ) • P) he
  intro g hg h hh
  rw [hc.law g hg h hh,nsmul_add,map_nsmul]

private def TailZero (H:Subgroup (Γ K)) (C:Row α β) (j:ℕ) : Prop:=
  ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
    ∀g∈U,(∀ i,(2:ℕ) • C g.val i=0) ∧ (∀i,j ≤ i → C g.val i=0)

include hα hm hl in
private theorem extinguish (hH:IsClosed (H:Set (Γ K))) (hc:Ready H t n e C)
    {j:ℕ} (hj:j<n) (h:TailZero H C (j+1)) : TailZero H C j:=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨U,ho,hn,hi,hz⟩:=h
  have mul (g f:H) (hf:f∈U) : C (g*f).val j=C f.val j+C g.val j:=by
    change C (g.val*f.val) j=_
    rw [hc.law g.val g.property f.val f.property,Pi.add_apply,skew_apply,
      sum_eq_single (0:ℕ)]
    · rw [Nat.choose_zero_right,one_smul,add_zero]
      exact congrArg (fun P : Geom α β => P + C g.val j)
        (geom_fixed_of_two hα hm hl (C f.val j)
          ((two_smul ℕ _).symm.trans ((hz _ hf).1 j)) g.val)
    · intro l _ hl
      rw [(hz _ hf).2 (j+l) (by omega),act_zero,nsmul_zero]
    intro he
    exact False.elim (he (mem_range.mpr (by omega)))
  have h₁:C (1:H).val j=0:=by
    have d:=mul 1 1 U.one_mem
    rw [one_mul,←two_smul ℕ,(hz _ U.one_mem).1] at d
    exact d
  let W:Subgroup H:={
    carrier:={g|g∈U ∧ C g.val j=0}
    one_mem':=⟨U.one_mem,h₁⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      exact ⟨U.mul_mem hg hf,by rw [mul g f hf,ef,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨hg,eg⟩
      have d:=mul g⁻¹ g hg
      rw [inv_mul_cancel,h₁,eg,zero_add] at d
      exact ⟨U.inv_mem hg,d.symm⟩ }
  have wo:IsOpen (W:Set H):=by
    apply W.isOpen_of_mem_nhds (g:=1)
    have w:Loc (fun g:H=>C g.val j):=(hc.loc j).pre continuous_subtype_val
    filter_upwards [ho.mem_nhds U.one_mem,w 1] with g hg eg
    exact ⟨hg,eg.trans h₁⟩
  have wp (g:H) (hg:g∈U) : g^2∈W:=by
    rw [pow_two]
    exact ⟨U.mul_mem hg hg,(mul g g hg).trans
      ((two_smul ℕ _).symm.trans ((hz _ hg).1 j))⟩
  obtain ⟨ow,iw⟩:=dyadic_core U W hn hi wo wp
  refine ⟨W.normalCore,ow,inferInstance,iw,fun g hg=>?_⟩
  have hw:=W.normalCore_le hg
  refine ⟨(hz _ hw.1).1,fun i hi=>?_⟩
  rcases hi.eq_or_lt with rfl|h
  · exact hw.2
  exact (hz _ hw.1).2 _ h

include hα hm hl in
theorem zero_rows (hH:IsClosed (H:Set (Γ K))) (hc:Ready H t n e C) :
    ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀g∈U,C g.val=0:=by
  induction e generalizing C with
  | zero=>
    refine ⟨⊤,isOpen_univ,inferInstance,⟨0,by simp⟩,fun g _=>funext fun j=>?_⟩
    simpa only [pow_zero,one_smul,Pi.zero_apply] using (hc.support _ g.property).kill j
  | succ e ih=>
    obtain ⟨U,ho,hn,hi,hz⟩:=ih hc.double
    have hd (r:ℕ) : TailZero H C (n-r):=by
      induction r with
      | zero=>
        rw [tsub_zero]
        exact ⟨U,ho,hn,hi,fun g hg=>
          ⟨fun j=>congrFun (hz g hg) j,(hc.support _ g.property).tail⟩⟩
      | succ r ih=>
        by_cases h:r<n
        · exact extinguish hα hm hl hH hc (by omega) (by rwa [show n-(r+1)+1=n-r by omega])
        rwa [show n-(r+1)=n-r by omega]
    have h:=hd n
    rw [tsub_self] at h
    obtain ⟨V,vo,vn,vi,vz⟩:=h
    exact ⟨V,vo,vn,vi,fun g hg=>funext fun j=>(vz _ hg).2 j (Nat.zero_le _)⟩

theorem mix_core (hH:IsClosed (H:Set (Γ K))) (hd:Ready H s n e D) (C:Row α β) :
    Core H (mix hα hm hl s n e C D):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=zero_rows hα hm hl hH hd
  refine ⟨U,ho,hn,hi,fun g _ j hj=>?_⟩
  rw [mix_prod,hz j hj,map_zero]
  refine prod_eq_one fun i _=>?_
  change pairing hα hm hl e (C g.val i) 0=1
  rw [pairing,Symbols.at_null]
  rfl


end ReciprocalSums.CrossPrime.Triad.Bank
end
