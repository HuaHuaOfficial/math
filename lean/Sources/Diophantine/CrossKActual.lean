import DotsCrossKPush
import DotsWeilActual

/-! Genuine dyadic pairing on an arbitrary split cubic, with a relative cup formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω ι Γ emb_zero)
open DotsWeil (Symbols unitPush UnitsAdd dyadic_even sign scalar_lg scalar scalar_inj times_nat push unit_divides)
open G5.CTSk
open scoped Classical
variable {F L:Type} [Field F] [Field L] [CharZero F] [CharZero L]
    {α β:F} {A B:L} (hα:α≠0) (hm:β≠0) (hl:α≠β)

abbrev native : Symbols (Geom α β) (UnitsAdd (Ω F)) :=
  data (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl)

def pairing (a:ℕ) (P Q:Geom α β) : (Ω F)ˣ :=
  ((native hα hm hl).pair (2^a) P Q).toMul

@[simp] theorem initial (P Q:Geom α β) : pairing hα hm hl 0 P Q=1:=by
  simp [pairing,Symbols.pair,Symbols.mill,Symbols.left]

theorem embed (ht₀:A≠0) (ht:B≠0) (hu:A≠B) (f:Ω F →+* Ω L) (h:f (ι F α)=ι L A) (h₂:f (ι F β)=ι L B)
    (a:ℕ) (P Q:Geom α β) :
    Units.map f.toMonoidHom (pairing hα hm hl a P Q)=
      pairing ht₀ ht hu a (onPoints f (model_map f h h₂) P) (onPoints f (model_map f h h₂) Q) :=
  congrArg Additive.toMul ((natural f h h₂ (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl)
    (emb_zero ht₀) (emb_zero ht) ((ι L).injective.ne hu)).pair (2^a) P Q)

theorem equivariant (σ:Γ F) (a:ℕ) (P Q:Geom α β) :
    Units.map σ.toRingHom.toMonoidHom (pairing hα hm hl a P Q)=
      pairing hα hm hl a (act (stable α β) σ P) (act (stable α β) σ Q) :=
  embed hα hm hl hα hm hl σ.toRingHom (σ.commutes α) (σ.commutes β) a P Q

theorem pairing_self (a:ℕ) (P:Geom α β) : pairing hα hm hl a P P=1:=
  congrArg Additive.toMul ((native hα hm hl).alternating (2^a) P)

theorem pairing_flip (a:ℕ) (P Q:Geom α β) :
    pairing hα hm hl a P Q=(pairing hα hm hl a Q P)⁻¹ :=
  congrArg Additive.toMul ((native hα hm hl).swapped (2^a) P Q)

variable {P Q R:Geom α β} {a:ℕ}

theorem bi_left (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) (hr:((2:ℕ)^a) • R=0) :
    pairing hα hm hl a (P+Q) R=pairing hα hm hl a P R*pairing hα hm hl a Q R:=by
  cases a with
  | zero=>simp
  | succ a=>exact congrArg Additive.toMul ((native hα hm hl).pair_first (dyadic_even a) hp hq hr)

theorem bi_right (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) (hr:((2:ℕ)^a) • R=0) :
    pairing hα hm hl a P (Q+R)=pairing hα hm hl a P Q*pairing hα hm hl a P R:=by
  cases a with
  | zero=>simp
  | succ a=>exact congrArg Additive.toMul ((native hα hm hl).pair_second (dyadic_even a) hp hq hr)

theorem root (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) :
    (pairing hα hm hl a P Q)^(2^a:ℕ)=1:=by
  cases a with
  | zero=>simp
  | succ a=>
    unfold pairing
    rw [←times_nat,Symbols.killed _ (dyadic_even a) hp hq]
    rfl

theorem commute (hp:((2:ℕ)^(a+1)) • P=0) (hq:((2:ℕ)^(a+1)) • Q=0) :
    pairing hα hm hl a (P+P) (Q+Q)=pairing hα hm hl (a+1) P Q^2:=by
  cases a with
  | zero=>rw [initial];simpa using (root hα hm hl hp hq).symm
  | succ a=>
    rw [pow_succ 2 (a+1)] at hp hq
    unfold pairing
    rw [pow_succ 2 (a+1),sq]
    exact congrArg Additive.toMul ((native hα hm hl).two_compat (dyadic_even a) hp hq)

theorem at_two (hp:(2:ℕ) • P=0) (hq:(2:ℕ) • Q=0) :
    pairing hα hm hl 1 P Q= -1 ↔ P≠0 ∧ Q≠0 ∧ P≠Q:=by
  have hs:(sign (Ω F)).toMul= -1:=by
    apply Units.ext
    exact scalar_lg (neg_ne_zero.mpr one_ne_zero)
  unfold pairing
  rw [pow_one,←hs,Additive.toMul.injective.eq_iff]
  exact sign_iff (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl) hp hq

theorem at_bottom (hp:(2:ℕ) • P=0) (a:ℕ) (Q:Geom α β) :
    pairing hα hm hl (a+1) P Q=pairing hα hm hl 1 P (((2:ℕ)^a) • Q):=by
  unfold pairing
  rw [pow_one,Symbols.to_two _ hp]

theorem separate (hp:((2:ℕ)^a) • P=0) (ep:P≠0) :
    ∃Q:Geom α β,((2:ℕ)^a) • Q=0 ∧ pairing hα hm hl a P Q≠1:=by
  cases a with
  | zero=>exact (ep (by simpa using hp)).elim
  | succ a=>
    obtain ⟨q,hq,h⟩:=separates (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl) a hp ep
    exact ⟨q,hq,fun e=>h (Additive.toMul.injective e)⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.embed
#print axioms DotsLift.CrossPrime.Triad.equivariant
#print axioms DotsLift.CrossPrime.Triad.pairing_self
#print axioms DotsLift.CrossPrime.Triad.bi_left
#print axioms DotsLift.CrossPrime.Triad.bi_right
#print axioms DotsLift.CrossPrime.Triad.root
#print axioms DotsLift.CrossPrime.Triad.commute
#print axioms DotsLift.CrossPrime.Triad.at_two
#print axioms DotsLift.CrossPrime.Triad.at_bottom
#print axioms DotsLift.CrossPrime.Triad.separate

end

/- Red 140 (consolidated before first elaboration). -/
/-! Relative local Kummer orthogonality. The cochain is defined on
the whole absolute group and is locally constant there. The root and
coboundary identities need only hold on the specified subgroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω ι Γ emb_zero)
open DotsWeil (Symbols unitPush UnitsAdd dyadic_even sign scalar_lg scalar scalar_inj times_nat push unit_divides)
open G5.CTSk Filter
open scoped Classical Topology
variable {F:Type} [Field F] [CharZero F] {α β:F} (hα:α≠0) (hm:β≠0) (hl:α≠β)
variable {P Q:Geom α β}

theorem natural_act (g:Γ F) :
    Symbols.Moves (native hα hm hl) (native hα hm hl) (actHom (stable α β) g) (push g) :=
  natural g.toRingHom (g.commutes α) (g.commutes β) (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl) (emb_zero hα) (emb_zero hm) ((ι F).injective.ne hl)

def barValue (n:ℕ) (P Q:Geom α β) (r:UnitsAdd (Ω F)) (g:Γ F) :=
  (native hα hm hl).bar n P Q r (actHom (stable α β) g) (push g)

theorem raw_loc (n:ℕ) (P Q:Geom α β) (r:UnitsAdd (Ω F)) (g:Γ F) :
    ∀ᶠ h:Γ F in 𝓝 g,barValue hα hm hl n P Q r h=barValue hα hm hl n P Q r g:=by
  have hc:Tendsto (fun h:Γ F=>g⁻¹*h) (𝓝 g) (𝓝 1):=by
    have h:Continuous (fun t:Γ F=>g⁻¹*t):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  have stab:∀ᶠ h:Γ F in 𝓝 1,h (scalar r)=scalar r:=
    (stabilizer_isOpen_of_isIntegral (K:=F) (scalar r)).mem_nhds
      (MulAction.stabilizer (Γ F) (scalar r)).one_mem
  filter_upwards [hc.eventually (act_stabilizer (stable α β) P),hc.eventually (act_stabilizer (stable α β) Q),
    hc.eventually stab] with h hp hq hr
  have eq (T:Geom α β) (ht:act (stable α β) (g⁻¹*h) T=T) : actHom (stable α β) h T=actHom (stable α β) g T:=by
    have e:=act_mul (h:=stable α β) g (g⁻¹*h) T
    rw [mul_inv_cancel_left,ht] at e
    exact e
  have es:push h r=push g r:=by
    apply scalar_inj
    change h (scalar r)=g (scalar r)
    exact (show h (scalar r)=(g*(g⁻¹*h)) (scalar r) by rw [mul_inv_cancel_left]).trans
      (congrArg g hr)
  unfold barValue Symbols.bar
  rw [eq P hp,eq Q hq,es]

theorem raw_mult (n:ℕ) (P Q:Geom α β) (r:UnitsAdd (Ω F)) (g h:Γ F) :
    (native hα hm hl).bar n P Q r ((actHom (stable α β) g).comp (actHom (stable α β) h))
        ((push g).comp (push h))=barValue hα hm hl n P Q r (g*h):=by
  have e:(actHom (stable α β) g).comp (actHom (stable α β) h)=actHom (stable α β) (g*h):=
    AddMonoidHom.ext fun T=>(act_mul (h:=stable α β) g h T).symm
  have d:(push g).comp (push h)=push (g*h):=by
    apply AddMonoidHom.ext
    intro z
    apply scalar_inj
    rfl
  rw [e,d];rfl

theorem relative_cup (a:ℕ) (H:Subgroup (Γ F)) (P Q:Geom α β)
    (hp:∀ g:Γ F,g∈H→act (stable α β) g (((2:ℕ)^a) • P)=((2:ℕ)^a) • P)
    (hq:∀ g:Γ F,g∈H→act (stable α β) g (((2:ℕ)^a) • Q)=((2:ℕ)^a) • Q) :
    ∃b:Γ F→(Ω F)ˣ,
      (∀g:Γ F,∀ᶠ h:Γ F in 𝓝 g,b h=b g) ∧
      (∀g:Γ F,g∈H→(b g)^(2^a:ℕ)=1) ∧
      ∀g:Γ F,g∈H→∀h:Γ F,h∈H→
        pairing hα hm hl a (act (stable α β) g P-P) (act (stable α β) g (act (stable α β) h Q-Q))=
          b g * Units.map g.toRingHom.toMonoidHom (b h) / b (g*h):=by
  cases a with
  | zero=>
    refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,
      fun _ _=>by simp,fun g _ h _=>by simp⟩
  | succ a=>
    let n:ℕ:=2^(a+1)
    have hn:Even n:=dyadic_even a
    obtain ⟨r,hr⟩:=unit_divides (show 0<n from pow_pos (by decide) _)
      ((native hα hm hl).prim n P Q)
    have p (g:Γ F) (hg:g∈H):n • actHom (stable α β) g P=n • P:=by
      rw [←map_nsmul];exact hp g hg
    have q (g:Γ F) (hg:g∈H):n • actHom (stable α β) g Q=n • Q:=by
      rw [←map_nsmul];exact hq g hg
    refine ⟨fun g=>(barValue hα hm hl n P Q r g).toMul,
      fun g=>(raw_loc hα hm hl n P Q r g).mono fun _ he=>congrArg Additive.toMul he,?_,?_⟩
    · intro g hg
      rw [←times_nat]
      exact congrArg Additive.toMul ((natural_act hα hm hl g).bar_killed hn (p g hg) (q g hg) hr)
    · intro g hg h hh
      have he:=(natural_act hα hm hl g).bar_cup hn (p g hg) (q h hh) r (push h)
      rw [raw_mult] at he
      exact congrArg Additive.toMul he

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.raw_loc
#print axioms DotsLift.CrossPrime.Triad.relative_cup
