typing: (
    globals().__setitem__(
        "__annotations__",
        type("Annotations", (dict,), {
            "__setitem__": lambda self, k, f: (
                globals().__setitem__(k, f(globals()[k])),
                dict.__setitem__(self, k, f)
            )
        })()
    ),
    lambda x: x
)[1] = 0

width: input = "Width [80]: "

width: lambda s: max(20, min(160, int(s))) if s.strip().isdigit() else 80

height: lambda w: max(10, w * 3 // 8) = width

escape: lambda f: lambda c: f(f, c, 0j, 0) = (
    lambda f, c, z, n:
        n if n == 64 or abs(z) > 2 else f(f, c, z*z+c, n+1)
)

shade: lambda p: lambda n: p[-1] if n == 64 else p[min(len(p)-2, int(n**0.5))] = " .:-=+*#%@"

image: lambda size: "\n".join(
    "".join(
        shade(escape(complex(
            -2.2 + 3.2*x/(size[0]-1),
            -1.2 + 2.4*y/(size[1]-1)
        )))
        for x in range(size[0])
    )
    for y in range(size[1])
) = (width, height)

image: print
