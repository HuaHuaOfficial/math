import DotsWeilPoints
import AstraHOne

/- Red 139 (consolidated before first elaboration). -/
/-! The dyadic pairing on the actual geometric point group, as field
units. No Galois basis is chosen. All formulas include the first level
N=1; compatibility at N=1 is the trivial identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsWeil
open DotsCurve AstraSelmer
open scoped Classical
variable {F L:Type} [Field F] [Field L] [CharZero F] [CharZero L]
    {m:F} {t:L} (hm:m≠0) (hl:m≠1)

abbrev native : Symbols (Geom m) (UnitsAdd (Ω F)) :=
  data (emb_zero hm) (emb_one hl)

theorem times_nat {k:Type} [Field k] (n:ℕ) (a:UnitsAdd k) : (n • a).toMul=a.toMul^n:=rfl

def pairing (a:ℕ) (P Q:Geom m) : (Ω F)ˣ :=
  ((native hm hl).pair (2^a) P Q).toMul

@[simp] theorem initial (P Q:Geom m) : pairing hm hl 0 P Q=1:=by
  simp [pairing,Symbols.pair,Symbols.mill,Symbols.left]

theorem embed (ht:t≠0) (hu:t≠1) (f:Ω F →+* Ω L) (h:f (ι F m)=ι L t)
    (a:ℕ) (P Q:Geom m) :
    Units.map f.toMonoidHom (pairing hm hl a P Q)=
      pairing ht hu a (onPoints f h P) (onPoints f h Q) :=
  congrArg Additive.toMul ((natural f h (emb_zero hm) (emb_one hl)
    (emb_zero ht) (emb_one hu)).pair (2^a) P Q)

theorem equivariant (σ:Γ F) (a:ℕ) (P Q:Geom m) :
    Units.map σ.toRingHom.toMonoidHom (pairing hm hl a P Q)=
      pairing hm hl a (act m σ P) (act m σ Q) :=
  embed hm hl hm hl σ.toRingHom (σ.commutes m) a P Q

theorem pairing_self (a:ℕ) (P:Geom m) : pairing hm hl a P P=1:=
  congrArg Additive.toMul ((native hm hl).alternating (2^a) P)

theorem pairing_flip (a:ℕ) (P Q:Geom m) :
    pairing hm hl a P Q=(pairing hm hl a Q P)⁻¹ :=
  congrArg Additive.toMul ((native hm hl).swapped (2^a) P Q)

variable {P Q R:Geom m} {a:ℕ}

theorem bi_left (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) (hr:((2:ℕ)^a) • R=0) :
    pairing hm hl a (P+Q) R=pairing hm hl a P R*pairing hm hl a Q R:=by
  cases a with
  | zero=>simp
  | succ a=>exact congrArg Additive.toMul ((native hm hl).pair_first (dyadic_even a) hp hq hr)

theorem bi_right (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) (hr:((2:ℕ)^a) • R=0) :
    pairing hm hl a P (Q+R)=pairing hm hl a P Q*pairing hm hl a P R:=by
  cases a with
  | zero=>simp
  | succ a=>exact congrArg Additive.toMul ((native hm hl).pair_second (dyadic_even a) hp hq hr)

theorem root (hp:((2:ℕ)^a) • P=0) (hq:((2:ℕ)^a) • Q=0) :
    (pairing hm hl a P Q)^(2^a:ℕ)=1:=by
  cases a with
  | zero=>simp
  | succ a=>
    unfold pairing
    rw [←times_nat,Symbols.killed _ (dyadic_even a) hp hq]
    rfl

theorem commute (hp:((2:ℕ)^(a+1)) • P=0) (hq:((2:ℕ)^(a+1)) • Q=0) :
    pairing hm hl a (P+P) (Q+Q)=pairing hm hl (a+1) P Q^2:=by
  cases a with
  | zero=>rw [initial];simpa using (root hm hl hp hq).symm
  | succ a=>
    rw [pow_succ 2 (a+1)] at hp hq
    unfold pairing
    rw [pow_succ 2 (a+1),sq]
    exact congrArg Additive.toMul ((native hm hl).two_compat (dyadic_even a) hp hq)

theorem at_two (hp:(2:ℕ) • P=0) (hq:(2:ℕ) • Q=0) :
    pairing hm hl 1 P Q= -1 ↔ P≠0 ∧ Q≠0 ∧ P≠Q:=by
  have hs:(sign (Ω F)).toMul= -1:=by
    apply Units.ext
    exact scalar_lg (neg_ne_zero.mpr one_ne_zero)
  unfold pairing
  rw [pow_one,←hs,Additive.toMul.injective.eq_iff]
  exact sign_iff (emb_zero hm) (emb_one hl) hp hq

theorem at_bottom (hp:(2:ℕ) • P=0) (a:ℕ) (Q:Geom m) :
    pairing hm hl (a+1) P Q=pairing hm hl 1 P (((2:ℕ)^a) • Q):=by
  unfold pairing
  rw [pow_one,Symbols.to_two _ hp]

theorem separate (hp:((2:ℕ)^a) • P=0) (ep:P≠0) :
    ∃Q:Geom m,((2:ℕ)^a) • Q=0 ∧ pairing hm hl a P Q≠1:=by
  cases a with
  | zero=>exact (ep (by simpa using hp)).elim
  | succ a=>
    obtain ⟨q,hq,h⟩:=separates (emb_zero hm) (emb_one hl) a hp ep
    exact ⟨q,hq,fun e=>h (Additive.toMul.injective e)⟩

end DotsWeil
#print axioms DotsWeil.embed
#print axioms DotsWeil.equivariant
#print axioms DotsWeil.pairing_self
#print axioms DotsWeil.bi_left
#print axioms DotsWeil.bi_right
#print axioms DotsWeil.root
#print axioms DotsWeil.commute
#print axioms DotsWeil.at_two
#print axioms DotsWeil.at_bottom
#print axioms DotsWeil.separate

end

/- Red 140 (consolidated before first elaboration). -/
/-! Relative local Kummer orthogonality. The cochain is defined on
the whole absolute group and is locally constant there. The root and
coboundary identities need only hold on the specified subgroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil
open DotsCurve AstraSelmer Filter
open scoped Classical Topology
variable {F:Type} [Field F] [CharZero F] {m:F} (hm:m≠0) (hl:m≠1)
variable {P Q:Geom m}

def push (g:Γ F) : UnitsAdd (Ω F) →+ UnitsAdd (Ω F) := unitPush g.toRingHom

theorem natural_act (g:Γ F) :
    Symbols.Moves (native hm hl) (native hm hl) (actHom m g) (push g) :=
  natural g.toRingHom (g.commutes m) (emb_zero hm) (emb_one hl) (emb_zero hm) (emb_one hl)

theorem unit_divides {n:ℕ} (hn:0<n) (z:UnitsAdd (Ω F)) :
    ∃r:UnitsAdd (Ω F),n • r=z:=by
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (scalar z) hn
  have h:y≠0:=by
    intro he
    rw [he,zero_pow hn.ne'] at hy
    exact scalar_ne z hy.symm
  refine ⟨lg y,scalar_inj ?_⟩
  unfold scalar
  rw [times_nat]
  change scalar (lg y)^n=scalar z
  rw [scalar_lg h,hy]

def barValue (n:ℕ) (P Q:Geom m) (r:UnitsAdd (Ω F)) (g:Γ F) :=
  (native hm hl).bar n P Q r (actHom m g) (push g)

theorem raw_loc (n:ℕ) (P Q:Geom m) (r:UnitsAdd (Ω F)) (g:Γ F) :
    ∀ᶠ h:Γ F in 𝓝 g,barValue hm hl n P Q r h=barValue hm hl n P Q r g:=by
  have hc:Tendsto (fun h:Γ F=>g⁻¹*h) (𝓝 g) (𝓝 1):=by
    have h:Continuous (fun t:Γ F=>g⁻¹*t):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  have stab:∀ᶠ h:Γ F in 𝓝 1,h (scalar r)=scalar r:=
    (stabilizer_isOpen_of_isIntegral (K:=F) (scalar r)).mem_nhds
      (MulAction.stabilizer (Γ F) (scalar r)).one_mem
  filter_upwards [hc.eventually (act_stabilizer P),hc.eventually (act_stabilizer Q),
    hc.eventually stab] with h hp hq hr
  have eq (T:Geom m) (ht:act m (g⁻¹*h) T=T) : actHom m h T=actHom m g T:=by
    have e:=act_mul g (g⁻¹*h) T
    rw [mul_inv_cancel_left,ht] at e
    exact e
  have es:push h r=push g r:=by
    apply scalar_inj
    change h (scalar r)=g (scalar r)
    exact (show h (scalar r)=(g*(g⁻¹*h)) (scalar r) by rw [mul_inv_cancel_left]).trans
      (congrArg g hr)
  unfold barValue Symbols.bar
  rw [eq P hp,eq Q hq,es]

theorem raw_mult (n:ℕ) (P Q:Geom m) (r:UnitsAdd (Ω F)) (g h:Γ F) :
    (native hm hl).bar n P Q r ((actHom m g).comp (actHom m h))
        ((push g).comp (push h))=barValue hm hl n P Q r (g*h):=by
  have e:(actHom m g).comp (actHom m h)=actHom m (g*h):=
    AddMonoidHom.ext fun T=>(act_mul g h T).symm
  have d:(push g).comp (push h)=push (g*h):=by
    apply AddMonoidHom.ext
    intro z
    apply scalar_inj
    rfl
  rw [e,d];rfl

theorem relative_cup (a:ℕ) (H:Subgroup (Γ F)) (P Q:Geom m)
    (hp:∀ g:Γ F,g∈H→act m g (((2:ℕ)^a) • P)=((2:ℕ)^a) • P)
    (hq:∀ g:Γ F,g∈H→act m g (((2:ℕ)^a) • Q)=((2:ℕ)^a) • Q) :
    ∃b:Γ F→(Ω F)ˣ,
      (∀g:Γ F,∀ᶠ h:Γ F in 𝓝 g,b h=b g) ∧
      (∀g:Γ F,g∈H→(b g)^(2^a:ℕ)=1) ∧
      ∀g:Γ F,g∈H→∀h:Γ F,h∈H→
        pairing hm hl a (act m g P-P) (act m g (act m h Q-Q))=
          b g * Units.map g.toRingHom.toMonoidHom (b h) / b (g*h):=by
  cases a with
  | zero=>
    refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,
      fun _ _=>by simp,fun g _ h _=>by simp⟩
  | succ a=>
    let n:ℕ:=2^(a+1)
    have hn:Even n:=dyadic_even a
    obtain ⟨r,hr⟩:=unit_divides (show 0<n from pow_pos (by decide) _)
      ((native hm hl).prim n P Q)
    have p (g:Γ F) (hg:g∈H):n • actHom m g P=n • P:=by
      rw [←map_nsmul];exact hp g hg
    have q (g:Γ F) (hg:g∈H):n • actHom m g Q=n • Q:=by
      rw [←map_nsmul];exact hq g hg
    refine ⟨fun g=>(barValue hm hl n P Q r g).toMul,
      fun g=>(raw_loc hm hl n P Q r g).mono fun _ he=>congrArg Additive.toMul he,?_,?_⟩
    · intro g hg
      rw [←times_nat]
      exact congrArg Additive.toMul ((natural_act hm hl g).bar_killed hn (p g hg) (q g hg) hr)
    · intro g hg h hh
      have he:=(natural_act hm hl g).bar_cup hn (p g hg) (q h hh) r (push h)
      rw [raw_mult] at he
      exact congrArg Additive.toMul he

end DotsWeil
#print axioms DotsWeil.raw_loc
#print axioms DotsWeil.relative_cup
