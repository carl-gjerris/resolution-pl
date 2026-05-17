

convert(c(X, Y), d(X, Y)).
convert(a, b).

l(pr(_)).
l(not(pr(_))).
l(X) :- var(X).
l(neg(X)) :- var(X).

cnf_step(Con, Res) :- 
    select(Dis, Con, Con0),
    select(Nl, Dis, Disn), 
    \+ l(Nl),
    (
        Nl = not(not(X)),
        Res = [[X | Disn] | Con0]
    ;
        Nl = or(X, Y),
        Res = [[X, Y | Disn] | Con0]
    ;
        Nl = and(X, Y),
        Res = [[X | Disn], [Y | Disn] | Con0]
    ;
        Nl = impl(X, Y),
        Res = [[not(X), Y | Disn] | Con0]
    ;
        Nl = not(or(X, Y)),
        Res = [[not(X) | Disn], [not(Y) | Disn] | Con0]
    ;
        Nl = not(and(X, Y)),
        Res = [[not(X), not(Y) | Disn] | Con0]
    ;
        Nl = not(impl(X, Y)),
        Res = [ [X | Disn], [not(Y) | Disn] | Con0]
    ).

cnf_aux(Con, Res) :-
    (cnf_step(Con, Con0), cnf_aux(Con0, Res), !) 
    ;
    Res = Con.

cnf(Formula, Cnf) :- cnf_aux([[Formula]], Cnf).

factor(Con0, Con) :-
    select(D, Con0, Con),
    member(X, D),
    member(not(X), D).

resolve(Con0, Con) :-
    select(D, Con0, C1),
    select(X, D, D0),
    select(E, C1, C2),
    select(not(X), E, E0),
    append(D0, E0, Resolution),
    Con = [Resolution | C2].


bound(X, Form) :- Form = forall(X, _).
bound(X, Form) :- Form = exists(X, _).
bound(X, not(Form)) :- bound(X, Form).
bound(X, Form) :- 
    (Form = and(L, R); Form = or(L, R); Form = impl(L, R)),
    (bound(X, L) ; bound(X, R)).

free(v(X), Form) :- sub_term(v(X), Form), \+ bound(X, Form).

nameapart(X, Y) :- Y = X.

%replace all non-bound occurences of X under v functor.
replace(X, F, Form0, Form) :-
    (
        Form0 = not(Sub),
        replace(X, F, Sub, Sn), Form = not(Sn)
    ;
        Form0 = v(X), Form = F
    ;
        Form0 = v(Y), Y \= X, Form = Form0
    ;
        Form0 = pr([Pred | Sts]),
        Form = pr([Pred | Stsn]),
        maplist(replace(X, F), Sts, Stsn)
    ;
        (
            Form0 = and(L, R), Form = and(Ln, Rn);
            Form0 = or(L, R), Form = or(Ln, Rn);
            Form0 = impl(L, R), Form = impl(Ln, Rn)
        ),
        replace(X, F, L, Ln),
        replace(X, F, R, Rn)
    ;
        (Form0 = forall(X, _) ; Form0 = exists(X, _)),
        Form = Form0, !
    ;
        (
            Form0 = forall(Y, Sub), Form = forall(Y, Subn);
            Form0 = exists(Y, Sub), Form = exists(Y, Subn)
        ),
        replace(X, F, Sub, Subn)
    ), !.

gfsym(Free, Fs) :- gensym(f, Fp), Fs = func([Fp | Free]).

skolemize_aux(Free, Form0, Form) :-
        (Form0 = and(L, R), Form = and(Ln, Rn);
        Form0 = or(L, R), Form = or(Ln, Rn);
        Form0 = impl(L, R), Form = impl(Ln, Rn)),
        skolemize_aux(Free, L, Ln), 
        skolemize_aux(Free, R, Rn).

skolemize_aux(Free, Form0, Form) :-
    Form0 = exists(X, Sub),
    gfsym(Free, F), replace(X, F, Sub, Sub0),
    skolemize_aux(Free, Sub0, Form).

skolemize_aux(Free, Form0, Form) :-
    Form0 = not(forall(X, Sub)),
    gfsym(Free, F), replace(X, F, not(Sub), Sub0),
    skolemize_aux(Free, Sub0, Form), !.

skolemize_aux(Free, Form0, Form) :-
    Form0 = not(exists(X, Sub)),
    skolemize_aux(Free, Sub, Subn), Form = not(exists(X, Subn)), !.

skolemize_aux(Free, Form0, Form) :-
    Form0 = forall(X, Sub),
    skolemize_aux(Free, Sub, Subn), Form = forall(X, Subn), !.


skolemize_aux(Free, Form0, Form) :-
    Form0 = not(F),
    skolemize_aux(Free, F, Fs), Form = not(Fs).

skolemize_aux(_, pr(P), pr(P)).
skolemize_aux(_, v(P), v(P)).

skolemize(Form, Skolem) :-
    findall(X, free(X, Form), Vars),
    skolemize_aux(Vars, Form, Skolem).

delete_quants(Form0, Form) :-
        (Form0 = and(L, R), Form = and(Ln, Rn);
        Form0 = or(L, R), Form = or(Ln, Rn);
        Form0 = impl(L, R), Form = impl(Ln, Rn)),
        delete_quants(L, Ln), 
        delete_quants(R, Rn).

delete_quants(Form0, Form) :-
    Form0 = not(F),
    Form = not(Fn),
    delete_quants(F, Fn).

delete_quants(Form0, Form) :-
    (Form0 = forall(_, F); form = exists(_, F)),
    delete_quants(F, Form).

delete_quants(v(Vn), v(Vn)).
delete_quants(pr(B), pr(B)).

name_apart(forall(X, Sub), forall(Vn, Subn)) :-
    gensym(x, Vn), replace(X, v(Vn), Sub, Subn0),
    name_apart(Subn0, Subn).

name_apart(exists(X, Sub), exists(Vn, Subn)) :-
    gensym(x, Vn), replace(X, v(Vn), Sub, Subn0),
    name_apart(Subn0, Subn).

name_apart(Form0, Form) :-
    (Form0 = and(L, R), Form = and(Ln, Rn);
    Form0 = or(L, R), Form = or(Ln, Rn);
    Form0 = impl(L, R), Form = impl(Ln, Rn)),
    name_apart(L, Ln), name_apart(R, Rn).

name_apart(not(Sub), not(Subn)) :- name_apart(Sub, Subn).
name_apart(pr(Ts), pr(Ts)).
name_apart(v(Vn), v(Vn)).

preproc(Form0, Form) :-
    name_apart(Form0, Form1),
    skolemize(Form1, Form2),
    delete_quants(Form2, Form3),
    cnf(Form3, Form).

