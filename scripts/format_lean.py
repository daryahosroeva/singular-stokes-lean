#!/usr/bin/env python3
"""Нормализация .lean файлов под linter.mathlibStandardSet."""

from pathlib import Path
import re

AUTHOR = "Daria"
YEAR = "2026"

COPYRIGHT_HEADER = (
    f"/-\n"
    f"Copyright (c) {YEAR} {AUTHOR}. All rights reserved.\n"
    f"Released under Apache 2.0 license as described in the file LICENSE.\n"
    f"Authors: {AUTHOR}\n"
    f"-/\n"
)


def normalize_file(path: Path) -> bool:
    raw = path.read_text(encoding="utf-8")
    # 1. Приводим переносы строк к LF и убираем хвостовые пробелы
    lines = [
        line.replace("\t", "  ").rstrip(" \t")
        for line in raw.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    ]
    # Убираем пустые строки в самом начале и конце
    while lines and lines[0] == "":
        lines.pop(0)
    while lines and lines[-1] == "":
        lines.pop()

    text = "\n".join(lines) + "\n"

    # 2. Добавляем стандартный заголовок Apache-2.0, если его ещё нет
    if not text.startswith("/-\nCopyright (c) "):
        text = COPYRIGHT_HEADER + text

    lines = text.splitlines()

    # 3. Находим конец блока import (после копирайта)
    idx = 0
    if lines[0] == "/-":
        while idx < len(lines) and lines[idx] != "-/":
            idx += 1
        idx += 1  # строка сразу после -/

    # Убираем лишние пустые строки между -/ и первым import
    while idx < len(lines) and lines[idx] == "":
        lines.pop(idx)

    import_end = idx
    while import_end < len(lines) and (
        lines[import_end].startswith("import ") or lines[import_end] == ""
    ):
        import_end += 1

    # Откатываемся до последней строки import
    last_import = import_end
    while last_import > idx and lines[last_import - 1] == "":
        last_import -= 1

    # Проверяем, есть ли модульный докстринг /-! после импортов
    after_imports = last_import
    while after_imports < len(lines) and lines[after_imports] == "":
        after_imports += 1

    has_mod_doc = after_imports < len(lines) and lines[after_imports].startswith("/-!")
    if not has_mod_doc and last_import > idx:
        module_title = path.stem
        doc_block = [
            "",
            "/-!",
            f"# {module_title}",
            "",
            f"Module `{module_title}` of `SingularStokes`.",
            "-/",
        ]
        # Оставляем ровно одну пустую строку до остального кода (если он есть)
        rest = lines[after_imports:]
        if rest:
            lines = lines[:last_import] + doc_block + [""] + rest
        else:
            lines = lines[:last_import] + doc_block

    # 4. Схлопываем тройные и более пустые строки до двух, гарантируем \n в конце
    normalized = re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).rstrip("\n") + "\n"

    if normalized != raw:
        path.write_text(normalized, encoding="utf-8", newline="\n")
        return True
    return False


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    targets = [root / "SingularStokes.lean"] + sorted((root / "SingularStokes").rglob("*.lean"))
    changed = 0
    for f in targets:
        if f.exists() and normalize_file(f):
            print(f"Formatted: {f.relative_to(root)}")
            changed += 1
    print(f"Done. Updated {changed} file(s).")


if __name__ == "__main__":
    main()#!/usr/bin/env python3
"""Нормализация .lean файлов под linter.mathlibStandardSet."""

from pathlib import Path
import re

AUTHOR = "Daria"
YEAR = "2026"

COPYRIGHT_HEADER = (
    f"/-\n"
    f"Copyright (c) {YEAR} {AUTHOR}. All rights reserved.\n"
    f"Released under Apache 2.0 license as described in the file LICENSE.\n"
    f"Authors: {AUTHOR}\n"
    f"-/\n"
)


def normalize_file(path: Path) -> bool:
    raw = path.read_text(encoding="utf-8")
    # 1. Приводим переносы строк к LF и убираем хвостовые пробелы
    lines = [line.rstrip(" \t") for line in raw.replace("\r\n", "\n").replace("\r", "\n").split("\n")]
    # Убираем пустые строки в самом начале и конце
    while lines and lines[0] == "":
        lines.pop(0)
    while lines and lines[-1] == "":
        lines.pop()

    text = "\n".join(lines) + "\n"

    # 2. Добавляем стандартный заголовок Apache-2.0, если его ещё нет
    if not text.startswith("/-\nCopyright (c) "):
        text = COPYRIGHT_HEADER + text

    lines = text.splitlines()

    # 3. Находим конец блока import (после копирайта)
    idx = 0
    if lines[0] == "/-":
        while idx < len(lines) and lines[idx] != "-/":
            idx += 1
        idx += 1  # строка сразу после -/

    # Убираем лишние пустые строки между -/ и первым import
    while idx < len(lines) and lines[idx] == "":
        lines.pop(idx)

    import_end = idx
    while import_end < len(lines) and (
        lines[import_end].startswith("import ") or lines[import_end] == ""
    ):
        import_end += 1

    # Откатываемся до последней строки import
    last_import = import_end
    while last_import > idx and lines[last_import - 1] == "":
        last_import -= 1

    # Проверяем, есть ли модульный докстринг /-! после импортов
    after_imports = last_import
    while after_imports < len(lines) and lines[after_imports] == "":
        after_imports += 1

    has_mod_doc = after_imports < len(lines) and lines[after_imports].startswith("/-!")
    if not has_mod_doc and last_import > idx:
        module_title = path.stem
        doc_block = [
            "",
            "/-!",
            f"# {module_title}",
            "",
            f"Module `{module_title}` of `SingularStokes`.",
            "-/",
        ]
        # Оставляем ровно одну пустую строку до остального кода (если он есть)
        rest = lines[after_imports:]
        if rest:
            lines = lines[:last_import] + doc_block + [""] + rest
        else:
            lines = lines[:last_import] + doc_block

    # 4. Схлопываем тройные и более пустые строки до двух, гарантируем \n в конце
    normalized = re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).rstrip("\n") + "\n"

    if normalized != raw:
        path.write_text(normalized, encoding="utf-8", newline="\n")
        return True
    return False


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    targets = [root / "SingularStokes.lean"] + sorted((root / "SingularStokes").rglob("*.lean"))
    changed = 0
    for f in targets:
        if f.exists() and normalize_file(f):
            print(f"Formatted: {f.relative_to(root)}")
            changed += 1
    print(f"Done. Updated {changed} file(s).")


if __name__ == "__main__":
    main()