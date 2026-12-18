import DotsWeilLaw

/-! A root-valued primitive for the Kummer cup. We work with the
coordinates before applying the Galois action, so three lifts in the
same fibre can be used over any subgroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsWeil.Symbols
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] (C:Symbols A D)
variable {n:ℕ} {p q p' q' p'' q'':A}

def aux (n:ℕ) (p q p' q':A):D :=
  C.mill n p q' - C.mill n p q + C.mill n q' p' - C.mill n q' p

def prim (n:ℕ) (p q:A):D := n • C.mill n q p - C.mill n q (n • p)

theorem aux_pow (hn:Even n) (hp:n • p'=n • p) (hq:n • q'=n • q) :
    n • C.aux n p q p' q' = C.prim n p' q' - C.prim n p q := by
  have ha:=C.mill_balance hn p q'
  have hb:=C.mill_balance hn p q
  rw [hq] at ha
  simp only [aux,prim,smul_add,smul_sub,hp,sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb]
  abel

private theorem slice (hn:Even n) (p a q b:A) (ha:n • a=0) :
    C.mill n (p+a) (q+b) - C.mill n (p+a) q - C.mill n p (q+b) + C.mill n p q =
      C.mill n a b - n • (C.c p a b + C.c q b (p+a) - C.c q b p) := by
  have hu:=C.test_even hn (p+a) q b
  have hv:=C.test_even hn p q b
  rw [edge,smul_add,ha,add_zero] at hu
  rw [edge] at hv
  have hw:=C.mill_add n p a b
  rw [ha,C.symm (n • p) 0,C.left,add_zero] at hw
  have hx:C.mill n (p+a) (q+b)=
      C.mill n (p+a) q + C.mill n (p+a) b -
      (n • C.c q b (p+a) - (C.c q b (n • p) + edge (C.s (n • p)) q b)) :=
    eq_sub_iff_add_eq.mpr (by rw [←hu];abel)
  have hy:C.mill n p (q+b)=
      C.mill n p q + C.mill n p b -
      (n • C.c q b p - (C.c q b (n • p) + edge (C.s (n • p)) q b)) :=
    eq_sub_iff_add_eq.mpr (by rw [←hv];abel)
  rw [hx,hy,eq_sub_iff_add_eq.mpr hw,smul_sub,smul_add]
  abel

private theorem clear_sign (hn:Even n) (p a q b:A) :
    n • (C.c p a b + C.c q b (p+a) - C.c q b p) =
    n • (C.c q b a + C.c p a (q+b) - C.c p a q) := by
  have he:=congrArg (fun t:D => n • t) (C.recip p a q b)
  simp only [edge,smul_sub,smul_add,C.signed hn,add_zero,sub_zero] at he
  simp only [smul_sub,smul_add]
  rw [←sub_eq_zero]
  calc
    _ = (n • C.c p a q+n • C.c p a b-n • C.c p a (q+b))-
        (n • C.c q b p+n • C.c q b a-n • C.c q b (p+a)) := by abel
    _ = 0 := sub_eq_zero.mpr he

theorem aux_delta (hn:Even n) (hp:n • p'=n • p) (hq:n • q''=n • q') :
    C.aux n p q p' q' + C.aux n p' q' p'' q'' - C.aux n p q p'' q''
      = C.pair n (p'-p) (q''-q') := by
  have ha:n • (p'-p)=0:=by rw [smul_sub,hp,sub_self]
  have hb:n • (q''-q')=0:=by rw [smul_sub,hq,sub_self]
  have hx:=C.slice hn p (p'-p) q' (q''-q') ha
  have hy:=C.slice hn q' (q''-q') p (p'-p) hb
  rw [C.clear_sign hn] at hx
  simp only [show p+(p'-p)=p' by abel,show q'+(q''-q')=q'' by abel] at hx hy
  calc
    _ = (C.mill n p' q'' - C.mill n p' q' - C.mill n p q'' + C.mill n p q') -
        (C.mill n q'' p' - C.mill n q'' p - C.mill n q' p' + C.mill n q' p) := by
          unfold aux
          abel
    _ = _ := by rw [hx,hy,pair];abel

end DotsWeil.Symbols
#print axioms DotsWeil.Symbols.aux_pow
#print axioms DotsWeil.Symbols.aux_delta

end

/-! Functoriality and root corrections. No choice of a cyclic
coordinate and no freeness of an auxiliary torsion module is used. -/
noncomputable section
set_option autoImplicit false
namespace DotsWeil.Symbols
variable {A D B J : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup B] [AddCommGroup J]
    {C:Symbols A D} {E:Symbols B J} {f:A →+ B} {g:D →+ J}

def Moves (C:Symbols A D) (E:Symbols B J) (f:A →+ B) (g:D →+ J) : Prop :=
  ∀ p q z, g (C.c p q z)=E.c (f p) (f q) (f z)

theorem Moves.mill (h:Moves C E f g) (n:ℕ) (p q:A) :
    g (C.mill n p q)=E.mill n (f p) (f q) := by
  unfold DotsWeil.Symbols.mill
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [h _ _ _,map_nsmul]

theorem Moves.pair (h:Moves C E f g) (n:ℕ) (p q:A) :
    g (C.pair n p q)=E.pair n (f p) (f q) := by
  unfold DotsWeil.Symbols.pair
  rw [map_sub,h.mill,h.mill]

theorem Moves.aux (h:Moves C E f g) (n:ℕ) (p q p' q':A) :
    g (C.aux n p q p' q')=E.aux n (f p) (f q) (f p') (f q') := by
  unfold DotsWeil.Symbols.aux
  simp only [map_sub,map_add,h.mill]

theorem Moves.prim (h:Moves C E f g) (n:ℕ) (p q:A) :
    g (C.prim n p q)=E.prim n (f p) (f q) := by
  unfold DotsWeil.Symbols.prim
  rw [map_sub,map_nsmul,h.mill,h.mill,map_nsmul]

def bar (C:Symbols A D) (n:ℕ) (p q:A) (r:D) (u:A →+ A) (v:D →+ D):D :=
  C.aux n p q (u p) (u q) + r - v r

variable {u u':A →+ A} {v v':D →+ D} {n:ℕ} {p q:A} {r:D}

theorem Moves.bar_killed (h:Moves C C u v) (hn:Even n)
    (hp:n • u p=n • p) (hq:n • u q=n • q) (hr:n • r=C.prim n p q) :
    n • C.bar n p q r u v=0 := by
  rw [bar,smul_sub,smul_add,C.aux_pow hn hp hq,←map_nsmul,hr,h.prim]
  abel

theorem Moves.bar_cup (h:Moves C C u v) (hn:Even n)
    (hp:n • u p=n • p) (hq:n • u' q=n • q) (r:D) (v':D →+ D) :
    C.pair n (u p-p) (u (u' q-q)) =
      C.bar n p q r u v + v (C.bar n p q r u' v') -
        C.bar n p q r (u.comp u') (v.comp v') := by
  have he:n • u (u' q)=n • u q := by rw [←map_nsmul,hq,map_nsmul]
  rw [map_sub,←C.aux_delta (q:=q) (p'':=u (u' p)) hn hp he]
  simp only [bar,map_add,map_sub,h.aux,AddMonoidHom.comp_apply]
  abel

end DotsWeil.Symbols
#print axioms DotsWeil.Symbols.Moves.pair
#print axioms DotsWeil.Symbols.Moves.bar_killed
#print axioms DotsWeil.Symbols.Moves.bar_cup
